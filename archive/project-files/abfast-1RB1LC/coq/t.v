From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Goal forall A ap k : Z, A mod 2 = ap -> A = 2 * k -> ap = 1 -> False. Proof. intros. lia. Qed.
From Coq Require Import Uint63.
Goal forall A ap k : Z, A mod 2 = ap -> A = 2 * k -> ap = 1 -> False. Proof. intros. lia. Qed.
