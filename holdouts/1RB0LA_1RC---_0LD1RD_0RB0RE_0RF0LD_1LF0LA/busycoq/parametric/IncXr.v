From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD.
From Coq Require Import String List.
Import ListNotations.
Open Scope string_scope.
Module IncXr.
Notation tm := Ours.tm.
Notation SA := A.
Lemma trig_P0 : forall l r, l <* [1;1;1;0;1;1;1;0;1] {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1] {{SA}}> [0;0;0;0;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. rule. Qed.
Lemma trig_P2 : forall l r, l <* [1;1;1;0;1;1;1;1;0;1] {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1] {{SA}}> [0;0;0;0;0;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. rule. Qed.
Lemma trig_PM : forall l r, l <* [1;1;1;0;1;1;0;1] {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1] {{SA}}> [0;0;0;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. rule. Qed.
End IncXr.
