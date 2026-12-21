# explore the end gadget: suffix driven by arbitrary carry (C) / borrow (B) inputs from the left
import sys
sys.path.insert(0,'.')
from dsim import rulecarry,tmcarry
import lstep3 as S
def norm(E):
    # collapse Q(m) spellings into (4,m-2) when m>=2 ... keep list form, compare by bits
    return E
def step(suf,tail,inp,left=60):
    E=[(left,0 if inp=='C' else 1)]+suf
    if inp=='B' and S.absorbs(E,1) is not False: return None   # borrow only when suffix doesn't absorb
    r=rulecarry(E,tail); src='rule'
    t=tmcarry(E,tail)
    if t is None: return ('HALT',)
    if r is not None and S.lbits(*r)!=S.lbits(*t): return ('MISMATCH',E,tail,r,t)
    if r is None: src='TM'
    E2,t2=(r if r is not None else t)
    return (src,E[0],E2[0],E2[1:],tuple(t2))
starts={'postA':([(0,6),(2,2),(2,2)],(3,'10111111')),
        'postB':([(6,1),(4,0),(0,4),(2,1),(2,1)],(1,''))}
if __name__=="__main__":
 for name,(suf,tail) in starts.items():
     print('==',name,suf,tail)
     frontier=[(suf,tail,'')]; seen=set()
     while frontier:
         suf,tail,path=frontier.pop()
         key=S.lbits(suf,tail)
         if key in seen: continue
         seen.add(key)
         for inp in 'CB':
             r=step(suf,tail,inp)
             if r is None: continue
             if r[0]!='rule':
                 print(path+inp,len(path)+1,suf,tail,'->',r)
                 continue
             frontier.append((r[3],r[4],path+inp))
     print('states',len(seen))
 