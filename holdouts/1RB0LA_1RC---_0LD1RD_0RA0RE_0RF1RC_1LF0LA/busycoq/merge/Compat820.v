From Coq Require Import List.
Lemma length_app {A} (l l' : list A) : length (l ++ l') = length l + length l'.
Proof. apply app_length. Qed.
Lemma length_rev {A} (l : list A) : length (rev l) = length l.
Proof. apply rev_length. Qed.
Lemma length_map {A B} (f : A -> B) (l : list A) : length (map f l) = length l.
Proof. apply map_length. Qed.
Lemma length_firstn {A} (n : nat) (l : list A) : length (firstn n l) = Nat.min n (length l).
Proof. apply firstn_length. Qed.
Lemma length_skipn {A} (n : nat) (l : list A) : length (skipn n l) = length l - n.
Proof. apply skipn_length. Qed.
