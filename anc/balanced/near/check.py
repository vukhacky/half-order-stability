#!/usr/bin/env python3
"""Full C verification. There is no check-selection or receipt mode."""
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions must be enabled")

import algebra
import thermal

ROOT=Path(__file__).resolve().parent
DATA=ROOT/'data'
LEVELS=(96,192,384,768)
TOTAL=(61952,23040,47616,194560)

def tables():
    assert {p.name for p in DATA.iterdir()}=={'profiles',*(f'F{n}' for n in LEVELS)}
    for n in LEVELS:
        lines=(DATA/f'F{n}').read_text().splitlines()
        assert len(lines)==2*n+1
        b=n if n==96 else 16
        for i,row in enumerate(lines,-n):
            entries=row.split()
            assert len(entries)==1+min(b,n-abs(i))
            assert all(t.isascii() and t.isdigit() and 0<=int(t)<=2**44 for t in entries)
            a=list(map(int,entries))
            assert all(x>=y for x,y in zip(a,a[1:]))
            if abs(i)==n:
                assert a==[0]
            if n==96 and i==0:
                assert a[94]>2**43 and a[94]==8800694108177
            if n==96 and i>=94:
                assert algebra.Rat(a[-1],2**44)+min(0,thermal.tilt(96,i))>=algebra.Rat(103*(96-i),9600)
    print('C four tables and strictness at balance checked',flush=True)

def main():
    if len(sys.argv)!=1:
        raise ValueError("this verifier accepts no options")
    tables()
    thermal.constants()
    algebra.check()
    with tempfile.TemporaryDirectory() as name:
        directory=Path(name)
        thermal.tangents(directory)
        for n in LEVELS:
            thermal.heat(directory,n)
        exe=directory/'mesh'
        flags=['-std=c++20','-O2','-Wall','-Wextra','-D_GLIBCXX_ASSERTIONS',
               '-fsanitize=undefined','-fno-sanitize-recover=all']
        subprocess.run(['g++','--param=ggc-min-expand=4','--param=ggc-min-heapsize=1024',*flags,str(ROOT/'mesh.cpp'),'-o',str(exe)],check=True)
        log=subprocess.run([str(exe),str(DATA),str(directory)],check=True,
                           text=True,stdout=subprocess.PIPE).stdout.splitlines()
        assert len(log)==len(LEVELS)+2 and log[0].startswith('C balanced knot ')
        for line,n,t in zip(log[1:-1],LEVELS,TOTAL,strict=True):
            assert line.startswith(f'C N={n} triangles={t} ') and line.endswith(' unresolved=0')
        assert log[-1]=='C angular inequalities complete'
        print(*log,sep='\n',flush=True)
    print('C finite checks complete',flush=True)

if __name__=='__main__':
    main()
