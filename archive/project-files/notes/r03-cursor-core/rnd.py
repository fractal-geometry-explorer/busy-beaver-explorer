import sys
from eng import engine, MACH
SEP=[0,0,1,1,0]
def build(toks):
    c=[]
    for t in toks:
        if t=='|': c+=SEP
        elif isinstance(t,int): c+=[0,1]*t
        else: c+=[int(x) for x in t]
    return c
def one(e0,toks,rounds=1):
    engine.T[('E',0)]=(1,1 if e0[1]=='R' else -1,e0[2])
    e=engine.Eng(build(toks)); res=[]
    for _ in range(rounds):
        s=e.steps
        if not e.run_event(): return 'HALT'
        res.append((e.steps-s,' '.join(e.tokens())))
    return res
if __name__=='__main__':
  for e0 in ('1RB','1LC','1RD'):
    print('=== E0',e0)
    for w in ['1','0','10','00','110','11','1110','01']:
      for a,b in [(5,6),(6,6),(5,7)]:
        toks=[9,'|',a,w,b,'|',3]
        r=one(e0,toks)
        print(f'{9} | {a} "{w}" {b} | 3   ->  ',r if r=='HALT' else r[0][1], '' if r=='HALT' else f'[{r[0][0]}]')
