import sys,subprocess
from sim import T
S='ABCDEF'
def load(step):
    out=subprocess.run(['./dump',str(step)],capture_output=True,text=True).stdout.split()
    h=int(out[0]); s=S.index(out[1]); tape=[int(c) for c in out[2]]
    return h,s,tape
def run_until(h,s,tape,pred,maxn=10**7):
    # tape list with padding; extends
    n=0
    while True:
        b=tape[h]; a,d,s2=T[(s,b)]; tape[h]=a; h+=d; s=s2; n+=1
        if h<0: tape.insert(0,0); h=0; return h,s,n,'L'
        if h>=len(tape): tape.append(0); return h,s,n,'R'
        if pred(h,s,n): return h,s,n,None
