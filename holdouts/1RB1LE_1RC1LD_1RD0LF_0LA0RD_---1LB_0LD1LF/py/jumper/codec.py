from lib import *
import subprocess
CODE={'1011':0,'1101':1,'1010':2,'1100':3}
INV={v:k for k,v in CODE.items()}
def events(n,R,maxev):
    B=n+5
    o=subprocess.run(['./evrun','0'+'1'*n+R,'0','F',str(B),str(maxev)],capture_output=True,text=True).stdout.strip().split('\n')
    ev=[(l.split()[0],int(l.split()[1]),l.split()[2],l.split()[4]) for l in o]
    return ev
def zwords(tapes,start):
    """find maximal stride-4 chains of valid code windows right of start, valid in all tapes"""
    L=min(map(len,tapes))
    ok=[all(t[c:c+4] in CODE for t in tapes) for c in range(L)]
    return [c for c in range(start,L-3) if ok[c]]
