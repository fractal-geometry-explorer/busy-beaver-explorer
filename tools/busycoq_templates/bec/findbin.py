# search BECv1 left binary counter rules HL2,HL3,HL4 (tape-order words), any digit width 1..DL
import sys; sys.path.insert(0,__import__('os').path.dirname(__file__))
from rules import *
T=parse(sys.argv[1]); DL=int(sys.argv[2]); found=0
for QL in 'ABCDEF':
  for dp in words(2):
    for D in range(1,DL+1):
      for d0 in words(D,D):
        r3=run(T,d0+dp,D-1,QL)          # HL3
        if not r3 or r3[0]!='R' or r3[3]==0: continue
        QR=r3[1]; w=r3[2]
        for k in range(0,len(w)-D+1):
          d1=w[:D]; d=w[D:]
          if len(d)!=k: continue
          if d1==d0: continue
          r2=run(T,d1+dp,D-1,QL)        # HL2: exits left in QL with window dp + d1'
          if not r2 or r2[0]!='L' or r2[1]!=QL or r2[2][:len(dp)]!=dp: continue
          d1p=r2[2][len(dp):]
          r4=run(T,d+d1p,len(d),QR)     # HL4
          if not r4 or r4[0]!='R' or r4[1]!=QR or r4[2]!=d0+d: continue
          found+=1; print('bin',QL,QR,"d'",dp,'d',d,'d0',d0,'d1',d1,"d1'",d1p)
print('found',found)
