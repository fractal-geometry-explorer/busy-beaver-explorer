import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import prove, ProofError
M="1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---"
D="0 110 110 1 0 1 0"
def T(v,k): 
    return f"(110)^{v}+{k}" if k>0 else f"(110)^{v}"
# templates: functions of offsets dict -> (start,end)
R={
 'drift_1':  (lambda o:(f"L {T('a',o['a']+1)} 1 {T('b',o['b'])} {D} {T('c',o['c']+1)} E> 0^inf", f"L {T('a',o['a']+1)} 0 {T('b',o['b']+2)} {D} {T('c',o['c'])} E> 0^inf"), ['a','b','c']),
 'drift_0':  (lambda o:(f"L {T('a',o['a']+1)} 0 {T('b',o['b'])} {D} {T('c',o['c']+1)} E> 0^inf", f"L {T('a',o['a'])} 1 {T('b',o['b']+3)} {D} {T('c',o['c'])} E> 0^inf"), ['a','b','c']),
 'drift_1_nod': (lambda o:(f"L {T('a',o['a']+1)} 1 {T('b',o['b'])} E> 0^inf", f"L {T('a',o['a']+1)} 0 {T('b',o['b']+1)} E> 0^inf"), ['a','b']),
 'drift_0_nod': (lambda o:(f"L {T('a',o['a']+1)} 0 {T('b',o['b'])} E> 0^inf", f"L {T('a',o['a'])} 1 {T('b',o['b']+2)} E> 0^inf"), ['a','b']),
 'generator': (lambda o:(f"0^inf 1 0 110 1 0 1 0 {T('x',o['x'])} {D} {T('c',o['c']+6)} E> 0^inf", f"0^inf 1 0 110 1 0 1 0 (110)^13 {D} {T('x',o['x'])} {D} {T('c',o['c'])} E> 0^inf"), ['x','c']),
 'passage': (lambda o:(f"L {T('y',o['y']+8)} {D} 0 {T('b',o['b'])} {D} {T('c',o['c']+9)} E> 0^inf", f"L {T('y',o['y'])} 0 (110)^18 {D} {T('b',o['b']+8)} {D} {T('c',o['c'])} E> 0^inf"), ['y','b','c']),
 'passage_nod': (lambda o:(f"L {T('y',o['y']+8)} {D} 0 {T('b',o['b']+1)} E> 0^inf", f"L {T('y',o['y'])} 0 (110)^18 {D} {T('b',o['b'])} E> 0^inf"), ['y','b']),
 'birth_0': (lambda o:(f"L {T('a',o['a']+1)} 0 {T('b',o['b'])} {D} {T('z',o['z'])} {D} E> 0^inf", f"L {T('a',o['a'])} 0 {T('b',o['b']+5)} {D} {T('z',o['z'])} 0 110 110 E> 0^inf"), ['a','b','z']),
 'birth_1': (lambda o:(f"L {T('a',o['a']+1)} 1 {T('b',o['b'])} {D} {T('z',o['z'])} {D} E> 0^inf", f"L {T('a',o['a'])} 1 {T('b',o['b']+5)} {D} {T('z',o['z'])} 0 110 110 E> 0^inf"), ['a','b','z']),
}
def ok(name,o):
    f,vs=R[name]; s,e=f(o)
    try: prove(M,name,s,e); return True
    except ProofError as ex: return False
res={}
for name,(f,vs) in R.items():
    o={v:30 for v in vs}
    if not ok(name,o): print(name,"FAILS at 30"); continue
    for v in vs:
        lo,hi=0,30
        while lo<hi:
            mid=(lo+hi)//2; o2=dict(o); o2[v]=mid
            if ok(name,o2): hi=mid
            else: lo=mid+1
        o[v]=lo
    assert ok(name,o)
    res[name]=o; print(name,o,flush=True)
print(res)
