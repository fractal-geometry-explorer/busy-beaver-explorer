import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import prove, ProofError
M="1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---"
D="0 110 110 1 0 1 0"
def T(v,k):
    return f"(110)^{v}+{k}" if k>0 else f"(110)^{v}"
R={
 'merge_one_one': (lambda o:(f"L {T('a',o['a']+1)} 1 1 {T('b',o['b'])} {D} {T('c',o['c']+1)} E> 0^inf", f"L {T('a',o['a']+1)} 1 0 {T('b',o['b']+2)} {D} {T('c',o['c'])} E> 0^inf"), ['a','b','c']),
 'merge_zero_one': (lambda o:(f"L {T('a',o['a']+1)} 0 1 {T('b',o['b'])} {D} {T('c',o['c']+1)} E> 0^inf", f"L {T('a',o['a']+1)} 0 0 {T('b',o['b']+2)} {D} {T('c',o['c'])} E> 0^inf"), ['a','b','c']),
 'merge_zero_zero': (lambda o:(f"L {T('a',o['a']+1)} 0 0 {T('b',o['b'])} {D} {T('c',o['c']+1)} E> 0^inf", f"L {T('a',o['a']+1)} 1 0 {T('b',o['b']+2)} {D} {T('c',o['c'])} E> 0^inf"), ['a','b','c']),
 'fast': (lambda o:(f"L {T('a',o['a']+2)} 1 0 {T('b',o['b'])} {D} {T('c',o['c']+1)} E> 0^inf", f"L {T('a',o['a'])} 1 0 {T('b',o['b']+4)} {D} {T('c',o['c'])} E> 0^inf"), ['a','b','c']),
 'fast_end_odd': (lambda o:(f"L {T('y',o['y'])} {D} 110 1 0 {T('b',o['b'])} {D} {T('c',o['c']+2)} E> 0^inf", f"L {T('y',o['y'])} 0 {T('b',o['b']+9)} {D} {T('c',o['c'])} E> 0^inf"), ['y','b','c']),
 'fast_end_even': (lambda o:(f"L {T('y',o['y'])} {D} 1 0 {T('b',o['b'])} {D} {T('c',o['c']+4)} E> 0^inf", f"L {T('y',o['y'])} 0 0 (110)^8 {D} {T('b',o['b'])} {D} {T('c',o['c'])} E> 0^inf"), ['y','b','c']),
}
def ok(name,o):
    f,vs=R[name]; s,e=f(o)
    try: prove(M,name,s,e); return True
    except ProofError as ex: return False
for name,(f,vs) in R.items():
    o={v:30 for v in vs}
    if not ok(name,o):
        f_,_=R[name]; s,e=f_(o)
        try: prove(M,name,s,e)
        except ProofError as ex: print(name,"FAILS at 30:",ex)
        continue
    for v in vs:
        lo,hi=0,30
        while lo<hi:
            mid=(lo+hi)//2; o2=dict(o); o2[v]=mid
            if ok(name,o2): hi=mid
            else: lo=mid+1
        o[v]=lo
    print(name,o,flush=True)
