import random,sys
from gfuzz import rep
from d3case import first,tk
def scan(s,l):
    for d in l:
        if d=='2': continue
        if d=='3':
            if s: s=False
            else: return None
        else: s=True
    return s
def lowc(d): return '3' if d in '23' else d
def Inv(ws,d0): return scan(False,ws+lowc(d0)) is not None
if __name__=='__main__':
    random.seed(int(sys.argv[1])); N=int(sys.argv[2]); bad=0; out=[]
    while len(out)<N:
        n=random.randint(1,9); ws=''.join(random.choice('m0123') for _ in range(n)); d0=random.choice('m0123')
        if not Inv(ws,d0): continue
        r=first(tk(ws,d0),steps=3000000)
        out.append((ws,d0,r))
        if r is None or r[0]=='HALT': print('BAD',ws,d0,rep(ws,d0),r); bad+=1
    print('bad',bad,'of',N)
    import pickle; pickle.dump(out,open(f'/tmp/gf_{sys.argv[1]}.pkl','wb'))
