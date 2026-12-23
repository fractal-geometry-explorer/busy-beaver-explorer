import random
from sim import T,word,rl
random.seed(5); shown=0; cnt={}
def tk(a): return str((a-1)//4) if a%4==1 else 'c%d'%((a-2)//4)
for t in range(4000):
    nb=random.randint(1,8); rs=[]
    for i in range(nb):
        last=i==nb-1; c=last or random.random()<0.2; m=random.choice([0,0,0,0,1,2,3])
        rs.append(4*m+(2 if c else 1))
    W=word(rs);G=8; tp=[0]*G+[0]*6+[0]+W+[0]*3000; pos=G+6;st=5;n=0;hi=G+8+len(W)
    while n<10**6:
        tr=T[(st,tp[pos])]; w,d,s=tr;tp[pos]=w;pos+=d;st=s;n+=1;hi=max(hi,pos+2)
        if pos<G: r='exit';break
        if pos==G and st==4 and tp[G]==1:
            r='ret' if tp[G:G+7]==[1,1,1,1,1,1,0] else 'wrong'; break
    cnt[r]=cnt.get(r,0)+1
    if r=='wrong' and shown<8: shown+=1; print(' '.join(tk(a) for a in rs),' => ',rl(tp,pos,st,G,hi))
print(cnt)
