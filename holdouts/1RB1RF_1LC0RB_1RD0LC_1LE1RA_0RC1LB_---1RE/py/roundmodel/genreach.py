# Writes ../../busycoq/BinDblReach.v: blank tape -> K(pi80 X43) through the first 43 rounds (kw.txt, first line dropped).
M={'D':'1110','o':'01110','0':'000','1':'010'}
P80='DoDoD1oDooDD1o1oo0oooDoooooooooooDoooooooooooooDoooo1D1oD1oD1ooooo1ooD1ooooD1ooo'
p80=''.join(M[c] for c in P80)
ws=[l.split() for l in open('kw.txt')]
L=['''(* Blank tape reaches the frozen prefix pi80 of 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE:
   53 steps to K Z0, then 43 rounds, each one P-call checked by bounded simulation. *)
From BusyCoq Require Import Individual62 Longitudinal BinDblRound BinDblFrozen.
Require Import String List.
Open Scope list.
Module BinDblReach.
Import BinDblRound BinDblFrozen.
Ltac edgeT := eapply sideRLs_c_spec with (T:=3000000); [vm_compute; reflexivity|st; reflexivity].
''']
Z=[w[4:].rstrip('0') for st,w in ws[:44]]
for i,z in enumerate(Z): L.append(f"Definition Z{i} : list Sym := [{';'.join(z)}].")
for i in range(43):
    L.append(f"Lemma r{i} : K (Z{i} *> 0inf) -[tm]->+ K (Z{i+1} *> 0inf).\nProof. apply round; unfold Z{i},Z{i+1}; edgeT. Qed.")
assert Z[43].startswith(p80)
L.append(f"Definition X43 : list Sym := [{';'.join(Z[43][len(p80):])}].")
L.append("Lemma Z43_eq : Z43 *> 0inf = pi80 *> X43 *> 0inf.\nProof. unfold Z43,pi80,X43; reflexivity. Qed.")
L.append("Lemma init : c0 -[tm]->* K (Z0 *> 0inf).\nProof. unfold K,Z0; es. Qed.")
chain=' '.join(f"eapply evstep_trans; [apply progress_evstep, r{i}|]." for i in range(43))
L.append("Lemma reach80 : c0 -[tm]->* K (pi80 *> X43 *> 0inf).\nProof. rewrite <- Z43_eq. eapply evstep_trans; [apply init|]. "+chain+" constructor. Qed.")
L.append("""(* So the machine runs forever as soon as the words after the frozen prefix have a set that holds X43
   and is closed under one round of the active zone: 27 calls, the port, 47 calls. *)
Lemma nonhalt_if_closed (S : side -> Prop) :
  S (X43 *> 0inf) ->
  (forall X, S X -> exists X', S X' /\\ sideRLs tm ([cV]^^27 ++ [cP] ++ [cV]^^47) X X') ->
  ~ halts tm c0.
Proof.
  intros H0 Hc Hh. apply (halts_evstep_iff _ _ _ reach80) in Hh. revert Hh.
  apply progress_nonhalt with (P := fun c => exists X, S X /\\ c = K (pi80 *> X)).
  - intros c [X [HX ->]]. destruct (Hc X HX) as [X' [HX' Hr]].
    exists (K (pi80 *> X')). split; [eauto|]. apply frozen_round80, Hr.
  - eauto.
Qed.""")
L.append("End BinDblReach.")
open('../../busycoq/BinDblReach.v','w').write('\n'.join(L)+'\n')
