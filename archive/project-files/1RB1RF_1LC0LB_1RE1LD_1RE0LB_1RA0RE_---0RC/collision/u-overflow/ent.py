import itertools
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s, x in enumerate('ABCDEF'):
    for b in range(2):
        y = TT[s][3*b:3*b+3]
        T[(x, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
UB=['0110','0010','1110']
def send(st,t):
    t=list(t);p=0;n=0
    while p>=0:
        if p>=len(t): t.append(0)
        o=T[(st,t[p])]
        if o is None: return 'HALT',t
        t[p],d,st=o;p+=d;n+=1
    return st,t
def dec(t):
    w=''.join(map(str,t)); ws=[w[i:i+4] for i in range(0,len(w),4)]
    s=ws[0]+' '; v=0
    try:
        ds=[UB.index(x) for x in ws[1:]]; v=sum(d*3**i for i,d in enumerate(ds)); s+='U=%d'%v
    except ValueError: s+=' '.join(ws[1:])
    return s
for st in 'ACDEFB':
  print('entry',st)
  for v in range(0,60,3):
    ds=[(v//3**i)%3 for i in range(6)]
    t=[int(c) for c in '1011'+''.join(UB[d] for d in ds)]
    r,t2=send(st,t)
    print('  v',v,r,dec(t2))
