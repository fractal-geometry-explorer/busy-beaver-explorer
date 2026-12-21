import sys
sys.setrecursionlimit(1000000)
from calc2 import g,Halt
log=[]
def VB(s,d):
  a,b,c=g(s,0),g(s,1),g(s,2)
  if a=='0':
    if b=='1': return '00'+s[2:]
    if c=='0': return '011'+s[3:]
    return '011'+VA(s[3:],d+1)
  if b=='0': return '11'+VB(s[2:],d+1)
  if c=='1': raise Halt('B111')
  r=VA(s[3:],d+1)
  if d<=int(sys.argv[2]): log.append((d,'B110',s[3:30],r[:30]))
  if g(r,0)=='0': return '1100'+VB(r[1:],d+1)
  if g(r,1)=='0': return '11011'+VA(r[2:],d+1)
  raise Halt('B110A11')
def VA(s,d):
  a,b,c=g(s,0),g(s,1),g(s,2)
  if a=='0': return '0'+VB(s[1:],d+1)
  if b=='0': return '00'+VB(s[2:],d+1)
  if c=='0': return '011'+VA(s[3:],d+1)
  raise Halt('A111')
t=open(sys.argv[1]).read().strip()
k=0
while t.startswith('00110'): t=t[5:];k+=1
print('k',k,t[:60])
r=VB(t,0)
print('res',r[:80])
for x in log: print(*x)
