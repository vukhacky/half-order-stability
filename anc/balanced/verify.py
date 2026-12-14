"""Offline replay of the finite assertions in HalfStab.tex. Run from a clean extraction."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import os
from pathlib import Path
import platform
import re
import resource
import runpy
import subprocess
import sys
import tempfile
from time import monotonic

ROOT=Path(__file__).resolve().parent
if not __debug__ or sys.flags.optimize:
    raise RuntimeError("optimized Python disables required assertions")
if sys.version_info<(3,11):
    raise RuntimeError("Python 3.11 or newer required")
if sys.platform!='linux' or sys.byteorder!='little' or sys.maxsize<2**60:
    raise RuntimeError("use 64-bit little-endian Linux")
TAGS=('up513','up1210','up25b','up50b')
EDGE=(2,5,Q(25,2),25,50)
EXPECTED=set("""
README.md CHECKS.md verify.py interval.hpp
models/bands.txt models/spline.txt base/check.py base/stop.cpp base/seven.cpp
product/check.py product/five.py product/inequalities.cpp product/profile.py
trees/check.py trees/dyadic.hpp trees/posterior.hpp trees/state.hpp trees/transition.hpp trees/tree.cpp
contact/check.py contact/weights.txt near/check.py near/algebra.py near/angular.hpp near/arithmetic.hpp
near/thermal.py near/mesh.cpp near/data/profiles near/data/F96 near/data/F192 near/data/F384
near/data/F768
""".split())|{f'{d}/{t}.txt' for d in ('trees','models') for t in TAGS}
# Guard against an accidentally disabled or replaced verification stage even
# if the user has rebuilt the file manifest. Data are checked semantically.
CODE_DIGEST="a8dcc876cb0434b1df8d091156f4c4ef05d423355872c8608ca1b7254169661f"

def require(ok,msg):
    if not ok:raise ValueError(msg)

def integrity():
    files=set()
    for p in ROOT.rglob('*'):
        require(not p.is_symlink(),f"symbolic link: {p}")
        if not p.is_dir():
            require(p.is_file(),f"not a regular file: {p}")
            files.add(p.relative_to(ROOT).as_posix())
    got=files-{'verify.log','SHA256SUMS'}
    require(got==EXPECTED,f"missing {EXPECTED-got}, unexpected {got-EXPECTED}")
    found={}
    for line in Path("SHA256SUMS").read_text("ascii").splitlines():
        value,name=line.split('  ',1)
        require(name in EXPECTED and name not in found and re.fullmatch('[0-9a-f]{64}',value),
                "invalid manifest entry")
        require(sha256(Path(name).read_bytes()).hexdigest()==value,"checksum mismatch in "+name)
        found[name]=value
    require(found.keys()==EXPECTED,"manifest incomplete")
    driver=Path('verify.py').read_bytes()
    require(driver.count(CODE_DIGEST.encode())==1,'driver digest')
    placeholder=b'__'+b'CODE__'
    found['verify.py']=sha256(driver.replace(CODE_DIGEST.encode(),placeholder)).hexdigest()
    code=''.join(f'{f} {found[f]}\n' for f in sorted(found)
                 if f.endswith(('.py','.cpp','.hpp')))
    require(sha256(code.encode()).hexdigest()==CODE_DIGEST,"verification source changed")
    return sha256(Path('SHA256SUMS').read_bytes()).hexdigest()

def joins():
    rows=Path('models/bands.txt').read_text('ascii').splitlines()
    require(len(rows)==4,"four bands required")
    last=None
    for i,row in enumerate(rows):
        tag,l,r,n=row.split()
        a,b=Q(int(l),10**12),Q(int(r),10**12)
        require(tag==TAGS[i] and (a,b)==(Q(EDGE[i])/1000,Q(EDGE[i+1])/1000)
                and int(n)==(11,6,4,4)[i],f"incorrect band boundary or model: {tag}")
        require(last is None or last==a,"uncovered noise interval")
        last=b
    z=Q(4473,100000)
    require(z*z==Q(20007729,10**10)>Q(1,500) and 1-2*z*z==Q(9959984542,10**10)
            and 1-2*last==Q(9,10) and 1-Q(2,500)==Q(249,250),"join failure")

def stage(argv,ending,log,env):
    start=monotonic()
    command=[sys.executable,'-I','-B','-u','-c',
             "import sys,runpy,pathlib; sys.argv=sys.argv[1:]; sys.path.insert(0,str(pathlib.Path(sys.argv[0]).resolve().parent)); runpy.run_path(sys.argv[0],run_name='__main__')",*argv]
    log("Running",*argv)
    last=""
    with subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env) as p:
        for line in p.stdout:
            last=line.rstrip()
            log(last)
        code=p.wait()
    require(code==0 and re.fullmatch(ending,last),f"incomplete stage {argv[0]}, exit {code}")
    log("Finished",argv[0],"in",round(monotonic()-start,3),"s")

def verify(jobs,log):
    require(jobs>=1,"jobs must be positive")
    first=integrity()
    log("Checked inputs",len(EXPECTED),"manifest",first)
    log("Host",platform.platform(),"Python",platform.python_version())
    log("Compiler",subprocess.check_output(['g++','--version'],text=True).splitlines()[0])
    joins()
    log("Exact joins verified. p = 1/500 and 1/20, near-end coverage through 20007729/10^10")
    # Check all source domains before the expensive stages. The actual tree
    # run repeats this construction and requires successful results for every pair.
    cells=runpy.run_path('trees/check.py')['inputs']()
    require(len(cells)==4*286,"incorrect cell domain")
    log("Domains and coefficient cones verified for all four bands")
    del cells
    with tempfile.TemporaryDirectory() as tmp:
        env={'PATH':os.environ["PATH"],'HOME':tmp,'TMPDIR':tmp,'LC_ALL':'C',
             'CCACHE_DISABLE':'1','UBSAN_OPTIONS':'halt_on_error=1'}
        stage(['contact/check.py'],r'contact verified: 1 band, [1-9]\d* scalar coefficients, [1-9]\d* matrix intervals, [1-9]\d* point rectangles',log,env)
        stage(['base/check.py'],'Base complete',log,env)
        stage(['product/check.py',str(jobs)],'Product complete',log,env)
        stage(['near/check.py'],'C finite checks complete',log,env)
        stage(['trees/check.py','--jobs',str(jobs)],'Trees complete',log,env)
    require(integrity()==first,"inputs changed during execution")

def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--jobs',type=int,default=2)
    args=p.parse_args()
    os.chdir(ROOT)
    start=monotonic()
    with os.fdopen(os.open('verify.log',os.O_WRONLY|os.O_TRUNC|os.O_CREAT|os.O_NOFOLLOW,0o600),'w') as stream:
        def log(*a):
            print(*a,flush=True)
            print(*a,file=stream,flush=True)
        try:
            verify(args.jobs,log)
        except BaseException as ex:
            log("FAILED",type(ex).__name__,str(ex))
            raise
        r=resource.getrusage(resource.RUSAGE_CHILDREN)
        log("Wall seconds",round(monotonic()-start,3),"child CPU seconds",round(r.ru_utime+r.ru_stime,3),
            "max child RSS KiB",r.ru_maxrss)
        log("PASS: all finite assertions of HalfStab.tex")
if __name__=='__main__':main()
