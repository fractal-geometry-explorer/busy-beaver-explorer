"""Shortcut for S1 epochs: harvest of the counter's trip-by-trip zone states, and replay of an epoch's end."""
import subprocess, sys, pickle, os
M='1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC'
HERE='/tmp/claude-0/res1/'
ROT={"001111"[i:]+"001111"[:i] for i in range(6)}
def recs(tape, steps, mode=0):
    p=subprocess.Popen([HERE+'dump2',M,str(steps),tape,str(mode)],stdout=subprocess.PIPE,text=True)
    try:
        for l in p.stdout:
            f=l.rstrip("\n").split(" ")
            if f[0] in ("HALT","END","OUT"): yield (f[0],); return
            if f[0]=="EPOCH": yield ("EPOCH",int(f[1]),int(f[2]),f[3] if len(f)>3 else ""); return
            # step a c d prefix pre L first6 |post
            yield (int(f[0]),int(f[1]),int(f[2]),int(f[3]),f[5],int(f[6]),f[7],f[8][1:],f[4][1:])
    finally: p.kill()
def is_ctr(r): return len(r)==9 and r[3]>=5 and r[5]>=60 and r[6] in ROT
def cstart(a,r,d,K): return "0111"+"00111"*a+"1"+"001"*a+"01111"*r+"0011111000111"+"001"*d+"1011110011"+"001111"*K+"0111"
def harvest(K, D0=60):
    out=[]
    for r in recs(cstart(12,1,D0,K), 10**13):
        if is_ctr(r): out.append((r[1],D0-r[3],r[4],6*K-r[5],r[6],r[7],r[8]))
        elif out: break
    a0=out[0][0]
    return [(a-a0,dd,pre,used,f6,post,pf) for a,dd,pre,used,f6,post,pf in out]
def first_ctr(n, tail="00111101111001"):
    for r in recs("01111"*n+tail, 10**13):
        if is_ctr(r): return r
        if len(r)<8: return r
def red(x,m): return x if x<3*m else 2*m+(x%m)
def end_even(n,H,m,margin=60):
    """predicted end of the S1 epoch E(n,S1), n even, by jumping over the counter phase (reduced counts mod m)"""
    assert n%2==0
    i=max(j for j in range(len(H)) if 3*n-H[j][3]>=margin)
    assert i<len(H)-1, "harvest too short"
    ao,dd,pre,used,f6,post,pf=H[i]
    a=2*n+2+ao; c=2*n; d=2*n-2-dd; L=3*n-used
    if m: a,c,d=red(a,m),red(c,m),red(d,m)
    tape="0"+pf+"00111"*a+"1"+"001"*c+"11100111"+"001"*d+pre+(f6*(L//6+1))[:L]+post
    for r in recs(tape,10**13,2): return r
if __name__=="__main__":
    real={}
    for l in open(HERE+'s1_100_611.txt'):
        f=l.split()
        if len(f)==5: real[int(f[1])]=f[4]
    H=harvest(int(sys.argv[2])); print(len(H),flush=True)
    m=int(sys.argv[1]); bad=0; tot=0
    for n in range(100,int(sys.argv[3]),2):
        r=end_even(n,H,m); tot+=1
        if r[-1]!=real[n]: bad+=1; print(n,r,real[n])
    print("mod",m,"mismatches",bad,"of",tot)
