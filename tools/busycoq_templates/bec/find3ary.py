# search side_3ary_Pos_inc_rule parameters (tape-order words) for a left counter.
import sys; sys.path.insert(0,__import__('os').path.dirname(__file__))
from rules import *
tm=sys.argv[1]; T=parse(tm); DL=int(sys.argv[2]) if len(sys.argv)>2 else 5
S='ABCDEF'; found=0
for QL in S:
  for qL in words(2):
    for D in range(1,DL+1):
      for d0 in words(D,D):
        # rule1: l rev(d0) [head at last cell of d0-block] qL r ; tape-order word W=d0t+qL, head at index D-1
        r1=run(T,d0+qL,D-1,QL)
        if not r1 or r1[0]!='R' or r1[3]==0: continue
        QR,w1=r1[1],r1[2]
        for k in range(0,len(qL)+3):
          if k>len(w1)-D: break
          d1=w1[:len(w1)-k] ; qR=w1[len(w1)-k:]
          if len(d1)!=D: continue
          r2=run(T,d1+qL,D-1,QL)
          if not r2 or r2[0]!='R' or r2[1]!=QR or r2[2][D:]!=qR: continue
          d2=r2[2][:D]
          r3=run(T,d2+qL,D-1,QL)
          if not r3 or r3[0]!='L' or r3[1]!=QL or r3[3]==0: continue
          if r3[2][:len(qL)]!=qL: continue
          d2p=r3[2][len(qL):]
          r4=run(T,qR+d2p,len(qR),QR)
          if not r4 or r4[0]!='R' or r4[1]!=QR or r4[2]!=d0+qR or r4[3]==0: continue
          if len({d0,d1,d2})<3: continue
          found+=1
          print('3ary',QL,QR,'qL',qL,'qR',qR,'d0',d0,'d1',d1,'d2',d2,"d2'",d2p)
print('found',found)
