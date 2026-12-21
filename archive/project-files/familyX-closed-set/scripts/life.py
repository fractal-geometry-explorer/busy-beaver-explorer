import sys, re
sys.path.insert(0,'.')
import vxrec as vx
from zparse import zparse
F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
E=int(sys.argv[1])
x=vx.VX(vx.M1); x.start()
ctx={'b':None,'last':None}
def rl(s): return re.sub(r'(D|o|i)\1{2,}', lambda m: m.group(1)+'^%d'%len(m.group(0)), s)
def rec(i,k=0):
    b=ctx['b']
    if b is None: return
    w=''.join(map(str,x.t)).rstrip('0')
    body=w[b:]
    s=rl(''.join(zparse(body)[1]))
    if s!=ctx['last']:
        ctx['last']=s; print(x.round_no, i-b, s[:110])
vx.REC=lambda self,i,k=0: rec(i,k)
while x.round_no<4*E+4:
    if x.round_no==4*E:
        w=x.word(); m=0
        while w.startswith('00110',5*m): m+=1
        ctx['b']=5*m+89
    if ctx['b'] is not None: ctx['b']+=1
    x.round()
