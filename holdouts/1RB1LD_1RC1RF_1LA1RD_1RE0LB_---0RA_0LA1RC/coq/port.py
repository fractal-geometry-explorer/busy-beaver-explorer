"""Make the twin's proof from busycoq pull request 146's file.

usage: python3 port.py M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.v M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.v
(the output equals PR 146's file with twin146.patch applied)
"""
import sys
HEADER = "(* 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC never halts.\n\n   This is pull request 146's proof for its twin 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD (Alex Havrilla),\n   run again on this machine's table.  The two machines write the same tape step for step (state C of the\n   twin is this machine's C after B reads 0 and E after D reads 0; the twin's E is this machine's F, its F\n   this machine's C), so only the machine-facing part changes: the step lemmas and the tactic tm_step_one,\n   and the right-facing configuration cfg_B, which is state E here except after B reads 0 on the far end\n   (cfg_Bc, state C).  Everything else, including the InvM5 invariant and the checked symbolic runs, is\n   unchanged. *)\n\n"
s=open(sys.argv[1]).read()
OLD="1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD"; NEW="1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC"
s=s.replace(OLD,NEW)
# step lemmas
a=s.index("Lemma tm_A0"); b=s.index("Lemma hd_const_sym")
steps="""Lemma tm_A0 : tm (A, S0) = Some (S1, R, B). Proof. reflexivity. Qed.
Lemma tm_A1 : tm (A, S1) = Some (S1, L, D). Proof. reflexivity. Qed.
Lemma tm_B0 : tm (B, S0) = Some (S1, R, C). Proof. reflexivity. Qed.
Lemma tm_B1 : tm (B, S1) = Some (S1, R, F). Proof. reflexivity. Qed.
Lemma tm_C0 : tm (C, S0) = Some (S1, L, A). Proof. reflexivity. Qed.
Lemma tm_C1 : tm (C, S1) = Some (S1, R, D). Proof. reflexivity. Qed.
Lemma tm_D0 : tm (D, S0) = Some (S1, R, E). Proof. reflexivity. Qed.
Lemma tm_D1 : tm (D, S1) = Some (S0, L, B). Proof. reflexivity. Qed.
Lemma tm_E1 : tm (E, S1) = Some (S0, R, A). Proof. reflexivity. Qed.
Lemma tm_F0 : tm (F, S0) = Some (S0, L, A). Proof. reflexivity. Qed.
Lemma tm_F1 : tm (F, S1) = Some (S1, R, C). Proof. reflexivity. Qed.

Ltac tm_step_one :=
  lazymatch goal with
  | |- (A, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_right tm A B S0 S1 l r tm_A0)
  | |- (A, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_left  tm A D S1 S1 l r tm_A1)
  | |- (B, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_right tm B C S0 S1 l r tm_B0)
  | |- (B, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_right tm B F S1 S1 l r tm_B1)
  | |- (C, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_left  tm C A S0 S1 l r tm_C0)
  | |- (C, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_right tm C D S1 S1 l r tm_C1)
  | |- (D, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_right tm D E S0 S1 l r tm_D0)
  | |- (D, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_left  tm D B S1 S0 l r tm_D1)
  | |- (E, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_right tm E A S1 S0 l r tm_E1)
  | |- (F, (?l, S0, ?r)) -[ tm ]-> _ => apply (@step_left  tm F A S0 S0 l r tm_F0)
  | |- (F, (?l, S1, ?r)) -[ tm ]-> _ => apply (@step_right tm F C S1 S1 l r tm_F1)
  end.

"""
s=s[:a]+steps+s[b:]
s=s.replace("(* Fast single-step lemmas for tm = 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD *)","(* Fast single-step lemmas for tm *)")
# cfg_B: the machine's E (entered by D reading 0); after B reads 0 it is C
s=s.replace("""Definition cfg_B (L R : list N) : Q * tape :=
  encLeft1 L {{C}}> encRight1 R.""","""Definition cfg_B (L R : list N) : Q * tape :=
  encLeft1 L {{E}}> encRight1 R.

Definition cfg_Bc (L R : list N) : Q * tape :=
  encLeft1 L {{C}}> encRight1 R.""")
s=s.replace("""Lemma step_B_succ_nil (a : N) (Lrest : list N) :
  cfg_B ((a + 1) :: Lrest) [] -[ tm ]->+ cfg_D (a :: Lrest) [1].
Proof.
  unfold cfg_B, cfg_D.""","""Lemma step_B_succ_nil (a : N) (Lrest : list N) :
  cfg_Bc ((a + 1) :: Lrest) [] -[ tm ]->+ cfg_D (a :: Lrest) [1].
Proof.
  unfold cfg_Bc, cfg_D.""")
s=s.replace("""  (sL {{C}}> repSymN S1 (d + 1) (S0 >> sR)) -[ tm ]->+""","""  (sL {{E}}> repSymN S1 (d + 1) (S0 >> sR)) -[ tm ]->+""")
s=s.replace("""    assert (h3 : (sL {{C}}> (S1 >> S1 >> repSymN S1 d (S0 >> sR))) -[ tm ]->+
                 ((S1 >> sL) {{C}}> (S1 >> repSymN S1 d (S0 >> sR)))).""","""    assert (h3 : (sL {{E}}> (S1 >> S1 >> repSymN S1 d (S0 >> sR))) -[ tm ]->+
                 ((S1 >> sL) {{E}}> (S1 >> repSymN S1 d (S0 >> sR)))).""")
s=s.replace("""  assert (h1 : (encLeft1 (0 :: bumpTop d L) {{B}}> encRight1 []) -[ tm ]->+
               cfg_B (1 :: bumpTop d L) []).
  { unfold cfg_B.""","""  assert (h1 : (encLeft1 (0 :: bumpTop d L) {{B}}> encRight1 []) -[ tm ]->+
               cfg_Bc (1 :: bumpTop d L) []).
  { unfold cfg_Bc.""")
s=HEADER+s
open(sys.argv[2],'w').write(s)
