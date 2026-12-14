"""Polynomial sign, grid and product inequality on eight closed intervals."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess,sys,runpy,tempfile
if not __debug__: raise RuntimeError('Enable assertions')

def add(*ps):
    return [sum(p[i] for p in ps if i<len(p)) for i in range(max(map(len,ps)))]

def mul(*ps):
    v=[1]
    for p in ps:
        t=[0]*(len(v)+len(p)-1)
        for i,a in enumerate(v):
            for j,b in enumerate(p):
                t[i+j]+=a*b
        v=t
    return v

def diff(p):
    return [i*p[i] for i in range(1,len(p))]

def wr(a,b):
    return add(mul(diff(a),b),mul([-1],a,diff(b)))

def curvature():
    D,E,H=[1,2,2],[0,2,2],[0,4]
    P=add(mul([1000],D,D,D),mul([672],H,D,D),mul([-174],H,H,D),mul([197],H,H,H))
    A=mul(H,add(P,mul([2000],D,E,E),mul([-1000],D,D,D)))
    B=mul(D,P)
    N=mul(D,wr(A,B))
    M=mul(P,P,E,diff(D))
    signs=wr(M,N)
    assert min(P)>0 and min(signs)>=0 and max(signs)>0
    print("G concavity: positive coefficients",sum(t>0 for t in signs),flush=True)

def run(jobs):
    curvature()
    with tempfile.TemporaryDirectory() as t:
        p=Path(t)
        grid=p/'ordinates'
        model=runpy.run_path("product/profile.py")
        runpy.run_path("product/five.py")['run'](model['profile']())
        model['make'](grid)
        exe=p/'contrast'
        subprocess.run(["g++","--param=ggc-min-expand=4","--param=ggc-min-heapsize=1024","-std=c++20","-O3","-ffp-contract=off","-fno-fast-math",
                        "-fsanitize=undefined","-fno-sanitize-recover=all",
                        "product/inequalities.cpp","-o",exe],check=True)
        def check(i):
            r=subprocess.run([exe,grid,str(i)],text=True,stdout=subprocess.PIPE,check=True)
            lines=r.stdout.splitlines()
            assert lines.pop()==f"complete {i}"
            rows=[list(map(int,line.split())) for line in lines]
            assert [x[:2] for x in rows]==[[i,j] for j in [3,0,1,2]]
            for _,_,n,depth,v in rows:assert n>0 and 0<=depth<90 and 0<v<2**61
            return rows
        with ThreadPoolExecutor(jobs) as pool:
            records=[x for rows in pool.map(check,range(8)) for x in rows]
        for i,name in enumerate(('lower radial','upper radial','separated','profile')):
            z=[x for x in records if x[1]==i]
            print("Product",name,"nodes",sum(x[2] for x in z),"least numerator",min(x[4] for x in z))
    print("Product complete")

if __name__=='__main__':run(int(sys.argv[1]))
