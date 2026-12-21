import sys, random
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
B=[G.Blank()]
base=G.ystr(G.overflow([],(1,4),B)[1])
toks=[(2,5),(2,1),(3,4),(4,3),(2,3),(3,5),(2,2)]
conv={t: G.ystr(G.overflow([t],(1,4),B)[1])[:-len(base)] for t in toks}
rnd=random.Random(1); ok=bad=0; ex=[]
for i in range(300):
    L=[rnd.choice(toks) for _ in range(rnd.randint(2,5))]   # nearest first
    y=G.ystr(G.overflow(L,(1,4),B)[1])
    pred=''.join(conv[t] for t in reversed(L))+base
    if y==pred: ok+=1
    else:
        bad+=1
        if len(ex)<8: ex.append((L,y,pred))
print('ok',ok,'bad',bad)
for L,y,p in ex: print(L,'\n  real',y,'\n  pred',p)
