"""Hybrid exact simulator at E-stops for 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA.
L: list of cells is too big; we keep L as list of tokens ['P',n] / 0 / 1 (left to right, top at the right).
E-stop pops/splits by the Lean rules; openings and round starts by plain TM steps on a materialized tape."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim import T
def cells_of(toks):
    out=[]
    for t in toks:
        if isinstance(t,list): out+= [1,0]*t[1]
        else: out.append(t)
    return out
def tokenize(c):
    toks=[]; i=0; n=len(c)
    while i<n:
        if i+1<n and c[i]==1 and c[i+1]==0:
            k=0
            while i+1<n and c[i]==1 and c[i+1]==0: k+=1; i+=2
            if toks and isinstance(toks[-1],list): toks[-1][1]+=k
            else: toks.append(['P',k])
        else: toks.append(c[i]); i+=1
    return toks
class St:
    def __init__(s,L,B): s.L=L; s.B=B
def tail(L,j):
    """last j cells of L (pads with 0 = blank)"""
    out=[]; i=len(L)-1
    while len(out)<j and i>=0:
        t=L[i]
        if isinstance(t,list):
            need=j-len(out); m=min(t[1],(need+1)//2)
            out=[1,0]*m+out if False else ([1,0]*m)+out
        else: out=[t]+out
        i-=1
    out=[0]*max(0,j-len(out))+out
    return out[-j:]
def drop(L,j):
    """remove last j cells"""
    while j>0:
        if not L: return  # blank
        t=L[-1]
        if isinstance(t,list):
            if 2*t[1]<=j: j-=2*t[1]; L.pop()
            else:
                q=j//2; t[1]-=q; j-=2*q
                if j==1: t[1]-=1; L.pop() if t[1]==0 else None; L.append(1); j=0
                if L and isinstance(L[-1],list) and L[-1][1]==0: L.pop()
        else: L.pop(); j-=1
def normalize(L):
    # retokenize last few tokens
    k=max(0,len(L)-4)
    head=L[:k]; c=cells_of(L[k:])
    t=tokenize(c)
    if head and isinstance(head[-1],list) and t and isinstance(t[0],list):
        head[-1][1]+=t[0][1]; t=t[1:]
    L[:]=head+t
def estep(L,B):
    """one E-stop move; returns kind"""
    c=tail(L,3)
    if not L: return 'start'
    if c[-1]==1:
        # pop: suffix 0 1^k 0 1 ; split: suffix 0 1^(k+1) 0 1 1
        if c[-2]==0:
            # count ones before that 0
            k=0
            while True:
                cc=tail(L,3+k)
                if cc[0]==0: break
                k+=1
                if k>10**6: raise Exception
            drop(L,k+3); normalize(L)
            if len(B)>=2: B[0]+=k; B[1]+=3
            else: B[0]+=k; B.append(3)
            return 'pop%d'%min(k,2)
        else:
            # ends 1 1: need 0 1 1 before -> 0 1^(k+1) 0 1 1
            cc=tail(L,3)
            if cc[0]!=0: return 'stuck'
            k=0
            while True:
                cc=tail(L,5+k)
                if cc[0]==0 and all(x==1 for x in cc[1:k+2]): break
                if cc[k+4-3]!=1: return 'stuck2'
                k+=1
            # verify pattern
            cc=tail(L,k+5); assert cc==[0]+[1]*(k+1)+[0,1,1], (cc,k)
            drop(L,k+5); normalize(L)
            B[:]=[k+1,B[0]+3]+B[1:]
            return 'split'
    else:
        if c[-2]==1: return 'open'
        return 'stuck3'
def tm_until_estop(L,B):
    """materialize and run the TM from the E-stop until the next E-stop"""
    lc=cells_of(L)
    pad=50
    tape=[0]*pad+lc+[0]
    for b in B: tape+= [1]*b+[0]
    tape+=[0]*pad
    p=pad+len(lc); s=4; steps=0
    while True:
        r=tape[p]; t=T[(s,r)]
        if t is None: return None,steps
        tape[p]=t[0]; p+=t[1]; s=t[2]; steps+=1
        if p<5: tape=[0]*pad+tape; p+=pad
        if p>len(tape)-5: tape+= [0]*pad
        if s==4 and tape[p]==0 and tape[p+1]==1: break
    a=0
    while a<p and tape[a]==0: a+=1
    Lc=tape[a:p] if a<p else []
    L[:]=tokenize(Lc)
    Bn=[]; j=p+1
    while j<len(tape):
        k=0
        while j<len(tape) and tape[j]==1: k+=1; j+=1
        if k==0: break
        Bn.append(k); j+=1
    B[:]=Bn
    return True,steps
