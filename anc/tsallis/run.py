"""Replay scalar certificates from the archive. No third-party dependencies."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PRIMARY = ['profiles/verify.py', 'profiles/verify_anchor.py',
           'contact/w1_check.py', 'contact/verify_contact.py', 'contact/central_check.py']
CROSS = ['checks/profiles_again.py', 'checks/point_again.py',
         'checks/energy_again.py', 'contact/verify_scale.py', 'checks/hc_again.py',
         'checks/w1_again.py']

def integrity():
    for row in (ROOT / 'SHA256SUMS').read_text().splitlines():
        sha, name = row.split('  ', 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != sha:
            raise ValueError('Digest mismatch: ' + name)
    print('Archive file digests match.', flush=True)

def run(label,argv,store):
    print('Running', label, flush=True)
    r = subprocess.run(argv,cwd=ROOT,stdout=subprocess.PIPE,text=True,check=True)
    if store:
        (ROOT/'logs').mkdir(exist_ok=True)
        (ROOT/'logs'/(Path(label).stem+'.log')).write_text(r.stdout)
    print(r.stdout.strip().splitlines()[-1],flush=True)

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cross',action='store_true',help='also use the alternative Python checks')
    ap.add_argument('--pair',action='store_true',help='add the optional C++20 check of the cited two-point input')
    ap.add_argument('--logs',action='store_true',help='replace recorded logs in a working copy')
    ap.add_argument('--integrity',action='store_true',help='verify SHA256SUMS before the run')
    args=ap.parse_args()
    if args.integrity:integrity()
    for filename in PRIMARY+(CROSS if args.cross else []):
        run(filename,[sys.executable,'-B',filename],args.logs)
    if args.pair:
        with tempfile.TemporaryDirectory() as folder:
            out=str(Path(folder)/'two-point')
            subprocess.run(['g++','-O2','-std=c++20','checks/verify_pair.cpp','-o',out],check=True,cwd=ROOT)
            run('pair',[out],args.logs)
    print('All requested finite checks passed.')
