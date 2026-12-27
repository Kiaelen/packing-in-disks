"""Bounded-batch Lean build and optional kernel replay. Python 3.9+."""
import argparse,os,re,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

ROOT=Path(__file__).resolve().parent

def chunks(items,n):
    for i in range(0,len(items),n):
        yield items[i:i+n]

def run(args,env):
    print("+",*args,flush=True)
    proc=subprocess.run(args,cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=proc.stdout.decode('utf-8',errors='replace')
    print(out,end='',flush=True)
    if proc.returncode or re.search(r'PANIC|uncaught exception|declaration uses .sorry.|error:',out):
        raise SystemExit(f"Failed: {args}")
    return out

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--batch',type=int,default=1,help='maximum numerical modules per build invocation')
    parser.add_argument('--replay',action='store_true',help='also recheck compiled declarations with Lean.Environment.replay')
    parser.add_argument('--audit-only',action='store_true',help='replay a complete build without rebuilding it')
    parser.add_argument('--packages',help='optional Lake package overrides file for preinstalled dependencies')
    args=parser.parse_args()
    if not 1<=args.batch<=12:parser.error('choose --batch between 1 and 12')
    env=dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS",str(args.batch))
    lake=['lake']+(['--packages='+str(Path(args.packages).resolve())] if args.packages else [])
    cases=sorted(p.stem for p in ROOT.glob('Cases*.lean'))
    if len(cases) != 59:
        raise SystemExit('Expected exactly 59 numerical modules')
    base=['Arithmetic','Geometric','BoundsProof','World','Capacity']
    glue=['ProofA','ProofC','ProofE']
    if not args.audit_only:
        run(lake+['build','+Arithmetic'],env)
        for group in chunks(cases,args.batch):
            run(lake+['build']+['+'+n for n in group],env)
        run(lake+['build','+BoundsProof','+World','+Capacity'],env)
        run(lake+['build','+DiskScore'],env)
        report=run(lake+['env','lean','-s32768','Twelve.lean'],env)
        report += run(lake+['env','lean','-s32768','DiskScore.lean'],env)
        public=['DiskScore.greatest_score','DiskScore.equal_at_optimum','DiskScore.unique_at_optimum',
                'least_radius','unique_packing','exact_capacity','least_squared','first_verified','second_verified']
        for t in public:
            m=re.search(r"'Twelve\."+re.escape(t)+r"' depends on axioms:\s*\[([^\]]+)\]",report)
            if m is None or {x.strip() for x in m[1].split(',')}!={'propext','Classical.choice','Quot.sound'}:
                raise SystemExit('Unexpected dependencies for '+t)
        print(f'All {len(public)} public axiom reports checked.',flush=True)
    if args.replay or args.audit_only:
        def replay(names):
            log=run(lake+['env','lean','-s32768','--run','Audit.lean']+names,env)
            if sorted(re.findall(r'^OK (\w+) ',log,re.M))!=sorted(names):
                raise SystemExit('Missing replay result')
            expected={'Arithmetic':{'Twelve.Ang.go._unsafe_rec','Twelve.Ang.visit._unsafe_rec'},
                      'Geometric':{'Twelve.Outer.Box.newton._unsafe_rec'}}
            allowed=sorted((n,s) for n in names for s in expected.get(n,()))
            if sorted(re.findall(r'^SKIP (\w+) (\S+)',log,re.M))!=allowed:
                raise SystemExit('Unexpected change in compiler-generated helpers')
            counts=re.findall(r'^OK (\w+) \((\d+) checked, (\d+) unsafe or partial skipped\)',log,re.M)
            if sorted(n for n,_,_ in counts)!=sorted(names) or any(
                int(total)<1 or int(skipped)!=len(expected.get(n,())) for n,total,skipped in counts):
                raise SystemExit('Unexpected replay counts')
        for n in base:replay([n])
        groups=list(chunks(cases,2))
        with ThreadPoolExecutor(max_workers=args.batch) as pool:
            list(pool.map(replay,groups))
        for n in glue+['Twelve','DiskScore']:replay([n])
        print('Replayed all 69 project modules.',flush=True)
    print('Checks completed.',flush=True)

if __name__=='__main__':main()
