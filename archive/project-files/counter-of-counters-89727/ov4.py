from sim import *
from gm import groups, fmt
import sys
N=int(sys.argv[1]); K=int(sys.argv[2]); start_after=int(sys.argv[3]) if len(sys.argv)>3 else 0
m=TM()
while m.n<N or not m.isBright(): m.step()
ev=[]  # (n, pos, kind)
cnt=0
prev=None
while cnt<K:
    if m.st=='B' and m.tape[m.p]==0 and m.tape[m.p+1]==0 and m.tape[m.p+2]==1:
        ev.append(m.n)
        # is it the first carry interface after a return? detect by previous event type
        if prev!='B':
            if m.n>=start_after:
                left=''.join(map(str,m.tape[m.lo:m.p]))
                g=groups(left)
                print(m.n, m.p-m.lo, (fmt(g) if g else 'NG:'+left[-20:])[-90:], '|', ''.join(map(str,m.tape[m.p:m.p+40])))
                cnt+=1
        prev='B'
    elif m.st=='C' and m.tape[m.p-1]==0 and m.tape[m.p-2]==1 and m.tape[m.p-3]==0:
        prev='C'
    if not m.step(): print('HALT'); break
    if m.isBright() and m.n>N+10: print('Bright',m.n); break
