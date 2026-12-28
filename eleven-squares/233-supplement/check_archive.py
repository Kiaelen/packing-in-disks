"""Check the historical receipt and the common input of both eight-site proofs."""
from fractions import Fraction as F
from pathlib import Path
import sys, json, re
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE/"candidate"))
import fresh
import short as s
import side_extended as v

def check(ok, what):
    if not ok:
        raise ValueError(what)

def audit(archive):
    receipt = archive/"receipt.json"
    check(fresh.digest(receipt) == "515c1f600e367944535d2c3b29075f35dc3a97b6861b0715e5dc8c916cb032c3", "receipt")
    rec = json.loads(receipt.read_bytes())
    check(rec["exitCode"] == 0 and rec["passed"] is True and rec["unchanged"] is True, "status")
    files = rec["sourceSHA256"]
    check(len(files) == 17 and fresh.manifest() == files, "candidate source set")
    for name, want in files.items():
        check(fresh.digest(HERE.parent/"checks"/"eleven"/name) == want, name)
    for name, key in [("fresh.py.txt","runner"), ("233.txt","log"), ("precheck.txt","precheck")]:
        check(fresh.digest(archive/name) == rec[key+"SHA256"], name)
    lines = (archive/"233.txt").read_text(encoding="utf8").splitlines()
    ok, levels = fresh.validate_log(lines)
    check(ok and levels == rec["levels"] and lines[-1] == rec["lastLine"], "trace")
    print("PASS archived receipt, historical driver, precheck, 17 source pairs, 2490 log lines and 10 levels")

def compare():
    src = (fresh.BASE/"side_extended.hpp").read_text(encoding="ascii")
    check(re.findall(r"\bconstexpr\s+int\s+count\s*=\s*(\d+)\s*;",src)==["3"],"window count")
    obj = json.loads((HERE/"cycle.json").read_bytes())
    beta, gamma, rows = obj["window"]
    check(len(v.WINDOWS)==3 and json.loads(json.dumps(v.WINDOWS[2]))==obj["window"], "window")
    v.configure(2)
    v.guards()
    check(F(beta,1000)==s.A and F(gamma,1000)==s.B and s.R==v.R==F(1107,500), "reference angles or radius")
    check([i for i,*_ in s.data]==[i for i in range(1,12) if i not in v.OMIT], "sites")
    for i,x,X,y,Y,d,q,t in s.data:
        check(rows[i-1]==[x,X,y,Y,d] and q==v.Q[i] and s.U[i]==v.U[i], "coordinates")
    cert = (fresh.BASE/"side_extended.cert").read_text(encoding="ascii").splitlines()
    check(len(cert)==3 and cert[2].split()==["F"]+[str(x) for pair in obj["pairs"] for x in pair], "certificate")
    weights = [row[-1] for row in s.walls]+[w for row in s.flat for w in row[-2:]]+[row[-1] for row in s.tilted]
    check(len(weights)==17 and weights==[w for i,w in obj["pairs"]] and sum(weights)==1055, "weights")
    check(s.verify()<=F(-453809073,10**10), "short margin")
    check(v.verify(obj["pairs"])*sum(weights)>F(10553,100000), "library margin")
    print("PASS common window, 17 weights, both rational margins")

if __name__=="__main__":
    audit(HERE/"archive")
    compare()
