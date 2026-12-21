# F248 case: after the first round (busycoq right pass with the D3 trigger), copy-end CE state -> RecT token form.
from gen3 import *
import json,sys
def L(xs): return '['+';'.join(map(str,xs))+']'
F=json.load(open('/mnt/project-files/translated-counter-higher/frozen_walkers.json'))
tau=F['F248'][:-1]
B=[0,0,0,0]+[0]*8+[1]*7
ev=run(tau,B+[0]*60,len(B))
n0=len(tau)-5          # prefix = 3 :: toks W
S1=ev[1][2]
assert S1[:n0]==tau[:n0]
es=[('E',S1[n0:],[0,1,1,1]+[0]*8+[1]*7)]+[(e[0],e[2][n0:],e[3]) for e in ev[1:]]
for e in es: print('(*',e,'*)',file=sys.stderr)
out=[];names=[]
for i in range(len(es)-1):
    k0,ti,ri=es[i]; k1,tj,rj=es[i+1]
    nm=f'f248_{i}'
    lhs=f'CE {L(ti[:-1])} {ti[-1]-1} X {{{{C}}}}> [1;1] *> {L(ri)} *> r'
    if k1=='E': rhs=f'tokside {L(tj)} X {{{{A}}}}> [0;0;0;0] *> {L(rj)} *> r'
    else:
        assert rj==[]; rhs=f'tokside {L(tj)} X <* [1;0] {{{{C}}}}> r'
    out.append(f"Lemma {nm}: forall X r, {lhs} -->*\n  {rhs}.\nProof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.")
    names.append((nm,ti,tj,k1,rj))
print('\n'.join(out))
# chain from the CE state (after round 1) on prefix 3 :: tau1
t0=es[0][1]; tailR=es[-1][1]
W='L'
lines=[f"Theorem f248_chain tau1 L r: t23 tau1 -> 1 <= length tau1 ->\n  CE ((3 :: tau1) ++ {L(t0[:-1])}) {t0[-1]-1} (L <* [0]) {{{{C}}}}> [1;1] *> {L(es[0][2])} *> r -->*\n  tokside ((3 :: tau1) ++ {L(tailR)}) ({'L'+' <* [1;1;1]'*(len(es)-2)} <* [0]) <* [1;0] {{{{C}}}}> r.",
       "Proof.\n  intros H23 Hl.\n  rewrite ce_app."]
for i,(lnm,ti,tj,k1,rj) in enumerate(names):
    if i>0:
        init=ti[:-1]; b=ti[-1]
        lines.append(f"  replace ((3 :: tau1) ++ {L(ti)}) with (((3 :: tau1) ++ {L(init)}) ++ [{b}]) by (rewrite <- app_assoc; reflexivity).")
        ri=es[i][2]
        lines.append(f"  follow (round_tok1 ((3 :: tau1) ++ {L(init)}) {b} ({W}) ({L(ri)} *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 {L(ti)} H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).")
        W=W+' <* [1;1;1]'
        lines.append("  rewrite ce_app. cbn [Nat.sub].")
    lines.append(f"  follow {lnm}. rewrite <- tokside_app.")
lines.append("  finish.\nQed.")
print('\n'.join(lines))
