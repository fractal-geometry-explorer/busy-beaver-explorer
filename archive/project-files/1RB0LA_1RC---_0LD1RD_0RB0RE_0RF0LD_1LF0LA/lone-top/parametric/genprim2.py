exec(open('/tmp/gc/prim.py').read().split("if __name__")[0])
def cl(xs): return '['+';'.join(map(str,xs))+']'
RlX={"0'":[1,1,1,1,0,1,1,1,0],"2'":[1,1,1,1,0,1,1,1,1,0],"-2'":[1,1,1,1,0,1,1,0],"4":[1,1,0,1,1,1,1,0]}
ErX={"0'":[0,0,0,0,1,1,1,0,0,1,1,1],"2'":[0,0,0,0,0,1,1,1,0,0,1,1,1],"-2'":[0,0,0,1,1,1,0,0,1,1,1],"4":[0,0,0,0,0,1,1,1,1,1,1]}
decX={"-2'":[1,1,1,0,1,1,0,1],"0'":[1,1,1,0,1,1,1,0,1],"2'":[1,1,1,0,1,1,1,1,0,1]}
ALL["4"]=[1,1,0,0,1,1,1]
for k in RlX:
    r=run_window(RlX[k],'A',[0,0,0,0],stop=lambda L,q,R,s: q=='A' and not L)
    print('erase',k, r[0]=='stop' and list(r[3])==[0]+ErX[k], ''.join(map(str,r[3])) if r[0]=='stop' else r)
# decode 4 after standard p
for p in 'm0123':
    st=lambda L,q,R,s: q=='A' and L==[1] and R and R[0]==0
    r=run_window(dec[p],'C',ALL['4']+[1],stop=st)
    print('dec4 p',p,r[0],''.join(map(str,r[1])) if r[0]=='exitR' else (''.join(map(str,r[3])) if r[0]=='stop' else r))
# standard digit after primed prev
for pp in decX:
    for w in 'm0123':
        r=run_window(decX[pp],'C',ALL[w]+[1],stop=lambda L,q,R,s: q=='A' and L==[1] and R and R[0]==0)
        print('prev',pp,'w',w,r[0],''.join(map(str,r[1])) if r[0]=='exitR' else (''.join(map(str,r[3])) if r[0]=='stop' else r))
out=[]
nm={"0'":'P0',"2'":'P2',"-2'":'PM',"4":'F4'}
for k in RlX:
    out.append(f"Lemma er_{nm[k]} : forall l r, l <* {cl(RlX[k])} {{{{SA}}}}> [0;0;0;0] *> r -[tm]->* l {{{{SA}}}}> {cl([0]+ErX[k])} *> r.\nProof. rule. Qed.")
def gen(name,Lw,Rw):
    r=run_window(Lw,'C',Rw,stop=lambda L,q,R,s: q=='A' and L==[1] and R and R[0]==0)
    if r[0]=='stop':
        return f"Lemma {name} : forall l r, l <* {cl(Lw)} {{{{C}}}}> {cl(Rw)} *> r -[tm]->* l <* [1] {{{{SA}}}}> {cl(r[3])} *> r.\nProof. rule. Qed."
    assert r[0]=='exitR' and r[2]=='C', r
    return f"Lemma {name} : forall l r, l <* {cl(Lw)} {{{{C}}}}> {cl(Rw)} *> r -[tm]->* l <* {cl(r[1])} {{{{C}}}}> r.\nProof. rule. Qed."
for p in 'm0123': out.append(gen(f"pd_F4_{p}",dec[p],ALL['4']+[1]))
for pp in decX:
    for w in 'm0123': out.append(gen(f"px_{nm[pp]}_{w}",decX[pp],ALL[w]+[1]))
s=open('/home/user/bb6/verify/TC_Primed.v').read().replace('End Primed.\n','\n'.join(out)+'\nEnd Primed.\n')
open('/home/user/bb6/verify/TC_Primed.v','w').write(s); print(len(out),'more rules')
