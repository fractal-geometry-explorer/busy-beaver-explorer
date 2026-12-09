"""Plain simulator and tokenisers for py/transient (the tape list of py/preov.py: PREOV=file, default preov.txt)."""
import os, sys
T={('A',0):(1,1,'B'),('A',1):(0,-1,'D'),('B',0):(0,-1,'C'),('B',1):(0,1,'E'),('C',0):(1,-1,'A'),('C',1):(0,1,'D'),
   ('D',0):(0,1,'B'),('D',1):(0,-1,'D'),('E',0):(1,1,'C'),('E',1):(1,1,'F'),('F',0):(1,1,'A'),('F',1):None}
def load(li,fn=None):
    fn=fn or os.environ.get('PREOV','preov.txt')
    f=open(fn).read().split('\n')[li].split(); lo=int(f[2]); p=int(f[3]); s=f[4]; cells=f[6]
    tape={}
    for i,c in enumerate(cells):
        if c=='1': tape[lo+i]=1
    return tape,p,s,lo,lo+len(cells)-1
def rtok(w):
    D={'010':'0','110':'1','100':'2'}; out=[]; i=0
    while i<len(w):
        if w[i:i+4]=='1010': out.append('X'); i+=4
        elif w[i:i+3] in D: out.append(D[w[i:i+3]]); i+=3
        else: out.append('['+w[i]+']'); i+=1
    return ''.join(out)
def ltok(w):
    # tokenise left part, reading right-to-left; print nearest-first
    W={'1000':'a','1010':'A','0110':'M','0100':'b','0101':'B','0001':'c','1101':'P'}
    out=[]; i=len(w)
    while i>0:
        for L in (4,3,1):
            if i-L>=0 and w[i-L:i] in W: out.append(W[w[i-L:i]]); i-=L; break
        else: out.append('['+w[i-1]+']'); i-=1
    return ''.join(out)
def s_of(tape,a,b): return ''.join(str(tape.get(i,0)) for i in range(a,b+1))
