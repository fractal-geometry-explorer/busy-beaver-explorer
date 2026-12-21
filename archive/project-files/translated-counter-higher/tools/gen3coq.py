from gen3 import *
import random
def L(xs): return '['+';'.join(map(str,xs))+']'
def gen():
    random.seed(1); out=[]; thms=[]
    for d in 'm012':
        P=''.join(random.choice('m012') for _ in range(5))
        tau=toks_of('2',P+d)
        B=[0,0,0,0]+[0,1,1,1,0,0,1,1,1]+[0]*8+[1]*7+[0]*12
        Bpos=4+9+8+7
        ev=run(tau,B+[0]*40,Bpos)
        n0=len(tau)-2
        es=[(e[0],e[2][n0:],e[3]) for e in ev]
        dn={'m':'m','0':'0','1':'1','2':'2'}[d]
        names=[]
        for i in range(len(es)-1):
            k0,ti,ri=es[i]; k1,tj,rj=es[i+1]
            nm=f'pc3_{dn}_{i}'
            lhs=f'CE {L(ti[:-1])} {ti[-1]-1} X {{{{C}}}}> [1;1] *> {L(ri)} *> r'
            if k1=='E': rhs=f'tokside {L(tj)} X {{{{A}}}}> [0;0;0;0] *> {L(rj)} *> r'
            else:
                assert rj==[] ; rhs=f'tokside {L(tj)} X <* [1;0] {{{{C}}}}> r'
            out.append(f"Lemma {nm}: forall X r, {lhs} -->*\n  {rhs}.\nProof. intros X r. unfold CE, tokside; cbn [fold_left tok lpow]. es' & X r. Qed.")
            names.append((nm,ti,tj,k1,rj))
        thms.append((d,es,names))
    return out,thms
if __name__=='__main__' and len(sys.argv)==1:
    out,thms=gen()
    print('\n'.join(out))
def chain_thm(d,es,names):
    k,t0,r0=es[0]
    tailR=es[-1][1]
    n=len(es)-1
    W='L'
    lines=[]
    nm=f'pc3_chain_{d}'
    wall_final='L'+' <* [1;1;1]'*n
    lines.append(f"Theorem {nm} tau1 L r: t23 tau1 -> 1 <= length tau1 ->\n  tokside ((3 :: tau1) ++ {L(t0)}) (L <* [0]) {{{{A}}}}> [0;0;0;0] *> {L(r0)} *> r -->*\n  tokside ((3 :: tau1) ++ {L(tailR)}) ({wall_final} <* [0]) <* [1;0] {{{{C}}}}> r.")
    lines.append("Proof.\n  intros H23 Hl.")
    for i,(lnm,ti,tj,k1,rj) in enumerate(names):
        init=ti[:-1]; b=ti[-1]
        lines.append(f"  replace ((3 :: tau1) ++ {L(ti)}) with (((3 :: tau1) ++ {L(init)}) ++ [{b}]) by (rewrite <- app_assoc; reflexivity).")
        ri=es[i][2]
        lines.append(f"  follow (round_tok1 ((3 :: tau1) ++ {L(init)}) {b} ({W}) ({L(ri)} *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 {L(ti)} H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).")
        W=W+' <* [1;1;1]'
        lines.append(f"  rewrite ce_app. cbn [Nat.sub]. follow {lnm}. rewrite <- tokside_app.")
    lines.append("  finish.\nQed.")
    return '\n'.join(lines)
if __name__=='__main__' and len(sys.argv)>1 and sys.argv[1]=='chain':
    out,thms=gen()
    print('\n'.join(chain_thm(d,es,names) for d,es,names in thms))
