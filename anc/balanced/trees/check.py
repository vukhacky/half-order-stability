#!/usr/bin/env python3
"""Check the continuous transition on all regenerated source cells."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from itertools import pairwise
import runpy
from math import comb, isqrt
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODELS = HERE.parent / 'models'
BITS = 49
PRICE = 10**9
BANDS = [('up513', 2, 5), ('up1210', 5, Q(25,2)),
         ('up25b', Q(25,2), 25), ('up50b', 25, 50)]  # p in thousandths

def require(ok, *what):
    if not ok:
        raise ArithmeticError(what)

def cap(m):
    return min((1-abs(m))*Q(4-j,4) + Q(sum((j-k)*comb(8,k) for k in range(j)),512)
               for j in range(5))

def geometry():
    # Intersections of successive affine upper bounds on each side.
    knots = {Q(-127,200)} | {Q(i,32) for i in range(-20,33)}
    for j in range(1,5):
        z = 1-Q(sum(comb(8,k) for k in range(j)),128)
        knots.add(z)
        if -z > Q(-127,200):
            knots.add(-z)
    result = {}
    for i,(a,b) in enumerate(pairwise(sorted(knots))):
        c,d = cap(a),cap(b)
        # C_8 is concave on this interval. Equality at its midpoint implies affinity.
        require(2*cap((a+b)/2)==c+d and 0<=min(c,d)<=max(c,d)<=Q(35,128), a,b)
        require(min(a-c,b-d)>=Q(-83,100) and max(a+c,b+d)<=1, 'child means', a,b)
        ratios = [Q(0),Q(1)] if b==1 else [Q(0),Q(1,64),Q(1,16),Q(1,4),Q(1,2),Q(1)]
        for j,(lo,hi) in enumerate(pairwise(ratios)):
            result[i,j] = a,b,c,d,lo,hi
    require(len(result)==286, 'source partition')
    return result

def prices(tag, cells):
    cert = {}
    for line in (HERE/(tag+'.txt')).read_text('ascii').splitlines():
        i,j,support,*row=map(int,line.split())
        require((i,j) in cells and (i,j) not in cert, tag,i,j,'unknown or duplicate cell')
        require(support in (0,1) and len(row)==48 and all(abs(n)<2**42 for n in row),
                tag,i,j,'price bounds')
        values=[]
        for start in range(0,48,6):
            a,b=row[start+4:start+6]
            require(min(a,b)>=0,tag,i,j,'support coefficients')
            values.extend(row[start:start+6]+[isqrt(a*b)])
        # h(high)/h(low) < 2, since h(p)/sqrt(p) is decreasing.
        _,_,a,b,_,u = cells[i,j]
        x = max(a,b)*u
        D,C = max(map(abs,row[::6])), max(0,*row[1::6])
        require(2*D*x+C*x*x < Q(9,20)*PRICE,tag,i,j,'slice weights')
        cert[i,j]=support,values
    require(cert.keys()==cells.keys(), tag, 'missing mandatory cell', cells.keys()-cert.keys())
    return cert

def payload(key, region, choice, pair, lo, hi):
    support,row=choice
    def lower(m):
        return int((2**39)*pair((1-abs(m))/2)[0])
    a,b,c,d,l,u = region
    shift = round(8*(a+b))
    args = [5*key[0]+key[1], shift, lo, hi]
    for v in region:
        args.extend((v.numerator,v.denominator))
    args.append(support)
    args.extend(lower(m+support*k*y) for y in (l,u) for m,k in ((a,c),(b,d)))
    return shift, ' '.join(map(str,args+row))+'\n'

def translate(row, p, q):
    """Horner substitution x -> x+p/q, returning the numerators over q^degree."""
    num=[row[-1]]
    den=1
    for c in reversed(row[:-1]):
        num=[p*a+q*b for a,b in zip(num+[0],[0]+num)]
        den*=q
        num[0]+=c*den
    return num, den

def tables(tag, shifts, tmp):
    a = [list(map(int,row.split())) for row in (MODELS/(tag+'.txt')).read_text().splitlines()]
    require(len(a)==23 and all(len(row)==10 for row in a),tag,'model')
    require(not any(any(row[1:]) for row in a[8:]), tag,'radial degree')
    def pack(out, v, d):
        for x in v:
            lower,rem = divmod(x<<BITS,PRICE*d)
            upper = lower+bool(rem)
            require(-(1<<77)<lower<=upper<1<<77, 'coefficient range')
            for n in (lower,upper):
                out.extend(n.to_bytes(16,'little',signed=True))
    costs = bytearray()
    for i in range(-96,97):
        pack(costs,*translate([r[0] for r in a],i,96))
    for shift in shifts:
        out = costs.copy()
        columns = [translate([r[j] for r in a[:8]],shift,16)[0] for j in range(1,10)]
        for x in zip(*columns):
            for center in range(65):
                # Q_i(y) and the polynomial Q_i(y)/y are translated separately.
                for v in ([0,*x],list(x)):
                    w,d = translate(v,center,64)
                    pack(out,w,d*16**7)
        require(len(out)==32*(193*23+8*65*19),tag,'table length')
        (tmp/f'{tag}.{shift}').write_bytes(out)

def inputs():
    data = (MODELS/'bands.txt').read_text('ascii').splitlines()
    bands=[(tag,int(lo),int(hi)) for tag,lo,hi,*_ in map(str.split,data)]
    require(bands==[(tag,lo*10**9,hi*10**9) for tag,lo,hi in BANDS],'strip joins')
    pair=runpy.run_path('product/profile.py')['profile']()
    cells = geometry()
    jobs=[]
    for tag,lo,hi in bands:
        coeffs=prices(tag,cells)
        for key,cell in cells.items():
            jobs.append((tag,key,*payload(key,cell,coeffs[key],pair,lo,hi)))
        print('Transition domain',tag,len(cells),'cells, supports checked',flush=True)
    return jobs

def solve(tmp, job):
    tag,key,shift,values = job
    proc = run([str(tmp/'tree'),str(tmp/f'{tag}.{shift}')],input=values,
               stdout=PIPE,stderr=PIPE,text=True)
    require(proc.returncode==0 and not proc.stderr,tag,key,proc.returncode,proc.stdout,proc.stderr)
    index,nodes,leaves,pruned,depth,retries = map(int,proc.stdout.split())
    require(index==5*key[0]+key[1] and nodes==2*leaves-1 and 0<=pruned<=leaves
            and 0<=depth<=112 and 0<=retries<leaves,tag,key,'incomplete subdivision')
    return (tag,key),(nodes,leaves,pruned,depth,retries)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--jobs',type=int,default=2)
    args=ap.parse_args()
    require(args.jobs>0,'jobs')
    jobs=inputs()
    with TemporaryDirectory() as tmpname:
        tmp=Path(tmpname)
        run(['g++','--param=ggc-min-expand=4','--param=ggc-min-heapsize=1024','-O3','-std=c++20','-fno-fast-math','-ffp-contract=off',
             '-fsanitize=undefined','-fno-sanitize-recover=undefined',
             '-DBITS='+str(BITS),str(HERE/'tree.cpp'),'-o',str(tmp/'tree')],check=True)
        for band,_,_ in BANDS:
            tables(band,{shift for tag,key,shift,row in jobs if tag==band},tmp)
        checked={}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures=[pool.submit(solve,tmp,job) for job in jobs]
            try:
                for f in as_completed(futures):
                    key,stats=f.result()
                    require(key not in checked,'duplicate result',key)
                    checked[key]=stats
                    if len(checked)%50==0:
                        print('Transitions',len(checked),'of',len(jobs),flush=True)
            except BaseException:
                for f in futures:
                    f.cancel()
                raise
        require(checked.keys()=={(tag,key) for tag,key,_,_ in jobs},'missing result')
        for band,_,_ in BANDS:
            ns,ls,pr,ds,rt=zip(*(v for (tag,key),v in checked.items() if tag==band))
            print(band,len(ns),'trees',sum(ns),'nodes',sum(ls),'leaves',sum(pr),
                  'excluded',max(ds),'max depth',sum(rt),'arithmetic retries',flush=True)
        print('Trees complete',flush=True)

if __name__=='__main__':
    main()
