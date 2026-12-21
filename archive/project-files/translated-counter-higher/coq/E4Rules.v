From BusyCoq Require Import Individual62 ES_v3 TCGenH HoldRules HoldMerge.
From Coq Require Import List.
Import ListNotations.
Lemma e24: forall l r, l <* [1;1;0] <* [1;1;1;1;0] {{A}}> [0;0;0;0] *> r -[HR.tm]->*
  l {{A}}> [0;0;0;0;1;1;1;0;0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma e34: forall l r, l <* [1;1;1;0] <* [1;1;1;1;0] {{A}}> [0;0;0;0] *> r -[HR.tm]->*
  l {{A}}> [0;0;0;0;0;1;1;1;0;0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
