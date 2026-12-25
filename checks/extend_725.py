"""Audit addendum to Probability Correction, equations (7), (11), (18).
Run with python3 -B checks/extend_725.py [--audit] from the project root.
Uses the unchanged check_repair.py in the supplied correction package.
No changes to covariances, hulls, rounding, meshes, depth or acceptance tests.
"""
from fractions import Fraction as F
from pathlib import Path
import sys, hashlib, importlib.util
if not __debug__: raise RuntimeError("Assertions must be enabled.")
if sys.argv[1:] not in ([], ['--audit']): raise SystemExit(__doc__)
file=Path(__file__).resolve().parent/'extra/Werner_Correction_Checks/check_repair.py'
assert hashlib.sha256(file.read_bytes()).hexdigest()=='d0c3d18b10b0331261e5f91e61db5d30482b064e01a6aef3befcc4525940e4f2'
spec=importlib.util.spec_from_file_location('repair',file)
s=importlib.util.module_from_spec(spec)
spec.loader.exec_module(s)
assert s.audit == ('--audit' in sys.argv)
assert s.Q == (10**27 if s.audit else 10**21)
assert s.Q % 10**13 == 0
# The old double rounding encloses the root at these two precisions.
# It need not do so at other scales. Guard the original file unchanged.
assert 7*s.ll**2 <= 9*s.Q**2 < 7*s.l**2
s.absolute_affine_check()
print("audit",s.audit,"scale",s.Q, "mesh", '1/125' if s.audit else '1/100')
print("delta/1e4 C/1e4 incoming/1e6 epsilon/1e13 leaf_counts min_integer_slack n error(display)")
e=F(0)
n=0
lengths=[]
for index,(d,k,top) in enumerate(s.schedule):
    # The only change to the one-step bound. Integer fixed point is exact here.
    fee=465 if index==0 else 510
    s.eps=s.floor(fee,10**13)
    cap=F(top,10**6)
    rate=F(k,10**4)
    step=F(fee,10**13)
    assert F(s.eps,s.Q)==step
    assert e<=cap and (1+rate)*cap+step<F(1,2)
    counts,slack=s.scan(s.floor(d,10000),s.floor(k,10000),s.floor(top,10**6))
    assert slack>0
    while e<=cap:
        e=e*(1+rate)+step
        n+=1
        assert 2*e<1
    lengths.append(n)
    print(d,k,top,fee,counts,slack,n,float(e),flush=True)
# Independent arithmetic via the exact geometric sum for each whole stage.
z=F(0)
for i,(d,k,top) in enumerate(s.schedule):
    steps=lengths[i]-(lengths[i-1] if i else 0)
    h=F(1)+F(k,10000)
    f=F(465 if i==0 else 510,10**13)
    def advance(m):return z*h**m+f*(h**m-1)/(h-1)
    assert steps>0 and advance(steps-1)<=F(top,10**6)<advance(steps)
    z=advance(steps)
assert z==e and n==725 and F(44898,10**5)<e<F(44899,10**5)
alpha=(1-2*e)/(1-e)
assert alpha>F(18515,10**5)
print("Stage endpoints",lengths)
print("Final e, pair bound, retained (display only)",float(e),float(1-2*e),float(alpha))
print("Exact length under revised schedule",n)
print("Assumes the analytical reduction of the supplied paper. No upper limit on locality follows.")
