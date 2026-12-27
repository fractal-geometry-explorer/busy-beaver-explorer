"""Plain simulation of the G13 machines (machine from $TM, default 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA)."""
import sys
import os
M=os.environ.get("TM","1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA")
def parse(m):
    T={}
    for i,s in enumerate(m.split('_')):
        for r in range(2):
            t=s[3*r:3*r+3]
            T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
T=parse(M)
def run(steps, cb):
    tape=bytearray(400000); p=200000; s=0
    for n in range(steps):
        r=tape[p]
        if s==4 and r==0 and tape[p+1]==1: cb(n,tape,p)
        t=T[(s,r)]
        if t is None: print("HALT",n); return
        tape[p]=t[0]; p+=t[1]; s=t[2]
