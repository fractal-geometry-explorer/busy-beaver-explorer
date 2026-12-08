import random,sys
exec(open('send1.py').read())
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
DEC={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
ENC={v:k for k,v in DEC.items()}
import itertools
res={}
for F in fr:
  for st in (0,4):
    outs={}
    for L in range(0,6):
      for T in itertools.product('012',repeat=L):
        for j in range(-1,L):
          T2=list(T)
          if j>=0:
            if j==0 or T2[j-1] not in '02': continue
            T2[j]+='*'
          X=[int(c) for c in F+''.join(ENC[d] for d in T2)]
          r=send(st,X)
          key=(r[0],r[1],''.join(map(str,r[2][:12]))) if len(r)==3 else r
          outs.setdefault(key,[]).append(' '.join(T2))
    print(F,st,[(k,len(v),min(v,key=len)) for k,v in outs.items()])
