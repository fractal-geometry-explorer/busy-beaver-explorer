(* A no-halt bound for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA from Round.round, by computation.
   Packets are run-length lists (bit, count in N). A round certificate is the list of Run steps and the count c of
   the last gap; the checker validates every side condition in N/Z, matches the steps with the packet and computes
   the next packet. chk_round_sound turns an accepted certificate into machine steps RS W -->* RS W'. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr
  OddX OddX2 Climb MarkX Bridge GapStep Middle LeadDesc Overflow OverSmall TailC RoundEnd Round.
From Coq Require Import List Lia ZArith NArith Bool.
Import ListNotations.
Module Chain.
Import Ours RoundEnd Round.Round.

Definition sb (b : bool) : Sym := if b then S1 else S0.
Definition PK := list (bool * N).
Fixpoint lp (p : PK) : list Sym :=
  match p with [] => [] | (b, k) :: p => [sb b]^^(N.to_nat k) ++ lp p end.
Definition tp (p : PK) (r : side) : side := lp p *> r.

Lemma lp_app p q : lp (p ++ q) = lp p ++ lp q.
Proof. induction p as [|[b k] p IH]; cbn; [reflexivity | rewrite IH, app_assoc; reflexivity]. Qed.
Lemma tp_app p q r : tp (p ++ q) r = tp p (tp q r).
Proof. unfold tp. rewrite lp_app, Str_app_assoc. reflexivity. Qed.

Lemma zeros_inf n : [S0]^^n *> (const S0) = const S0.
Proof.
  induction n as [|n IH]; [reflexivity|].
  cbn [lpow]. rewrite Str_app_assoc, IH. cbn. symmetry. apply const_unfold.
Qed.

(* normal form: no zero counts, no two neighbouring runs of the same bit *)
Fixpoint norm_aux (b : bool) (k : N) (p : PK) : PK :=
  match p with
  | [] => if (k =? 0)%N then [] else [(b, k)]
  | (b', k') :: p =>
      if (k' =? 0)%N then norm_aux b k p
      else if Bool.eqb b b' then norm_aux b (k + k') p
      else (if (k =? 0)%N then [] else [(b, k)]) ++ norm_aux b' k' p
  end.
Definition norm (p : PK) : PK := norm_aux false 0 p.

Lemma norm_aux_lp b k p : lp (norm_aux b k p) = [sb b]^^(N.to_nat k) ++ lp p.
Proof.
  revert b k. induction p as [|[b' k'] p IH]; intros b k; cbn [norm_aux].
  - destruct (N.eqb_spec k 0) as [->|]; cbn; [reflexivity | rewrite app_nil_r; reflexivity].
  - destruct (N.eqb_spec k' 0) as [->|Hk'].
    + rewrite IH. reflexivity.
    + destruct (Bool.eqb b b') eqn:E.
      * apply Bool.eqb_prop in E as ->. rewrite IH. cbn [lp].
        rewrite N2Nat.inj_add, lpow_add, app_assoc. reflexivity.
      * rewrite lp_app, IH. cbn [lp].
        destruct (N.eqb_spec k 0) as [->|]; cbn; [reflexivity | rewrite app_nil_r; reflexivity].
Qed.
Lemma norm_lp p : lp (norm p) = lp p.
Proof. unfold norm. rewrite norm_aux_lp. reflexivity. Qed.

(* drop trailing zero runs: blank tape absorbs them *)
Definition strip0 (p : PK) : PK :=
  rev' (match rev' p with (false, _) :: q => q | q => q end).
Definition canon (p : PK) : PK := strip0 (norm p).
Lemma strip0_tp p : tp (strip0 p) (const S0) = tp p (const S0).
Proof.
  unfold strip0, rev'. rewrite <- !rev_alt. remember (rev p) as q eqn:Eq.
  assert (Hp : p = rev q) by (subst q; symmetry; apply rev_involutive). rewrite Hp. clear Hp Eq p.
  destruct q as [|[[|] k] q]; try reflexivity.
  cbn [rev]. rewrite tp_app. f_equal. unfold tp.
  change (lp [(false, k)]) with ([sb false]^^(N.to_nat k) ++ []). rewrite app_nil_r. symmetry. apply zeros_inf.
Qed.
Lemma canon_tp p : tp (canon p) (const S0) = tp p (const S0).
Proof. unfold canon. rewrite strip0_tp. unfold tp. rewrite norm_lp. reflexivity. Qed.

(* drop a prefix P (in normal form, ending in zeros) from W *)
Fixpoint dropp (P W : PK) : option PK :=
  match P with
  | [] => Some W
  | (b, k) :: P' =>
      match P' with
      | [] => match W with
              | [] => if b then None else Some []
              | (b', k') :: W' => if Bool.eqb b b' && (k <=? k')%N then Some ((b', k' - k)%N :: W') else None
              end
      | _ => match W with
             | [] => None
             | (b', k') :: W' => if Bool.eqb b b' && (k =? k')%N then dropp P' W' else None
             end
      end
  end.
Lemma dropp_sound P W R : dropp P W = Some R -> tp W (const S0) = tp P (tp R (const S0)).
Proof.
  revert W R. induction P as [|[b k] P IH]; intros W R H; cbn [dropp] in H.
  - injection H as <-. reflexivity.
  - destruct P as [|pb P'].
    + destruct W as [|[b' k'] W].
      * destruct b; [discriminate|]. injection H as <-. unfold tp. cbn. rewrite app_nil_r, zeros_inf. reflexivity.
      * destruct (Bool.eqb b b' && (k <=? k')%N) eqn:E; [|discriminate]. injection H as <-.
        apply andb_prop in E as [E1 E2]. apply Bool.eqb_prop in E1 as ->. apply N.leb_le in E2.
        unfold tp. cbn [lp]. rewrite app_nil_r, !Str_app_assoc.
        rewrite <- (Str_app_assoc ([sb b']^^(N.to_nat k))), <- lpow_add.
        replace (N.to_nat k + N.to_nat (k' - k)) with (N.to_nat k') by lia. reflexivity.
    + destruct W as [|[b' k'] W]; [discriminate|].
      destruct (Bool.eqb b b' && (k =? k')%N) eqn:E; [|discriminate].
      apply andb_prop in E as [E1 E2]. apply Bool.eqb_prop in E1 as ->. apply N.eqb_eq in E2 as ->.
      specialize (IH W R H). unfold tp in *. cbn [lp] in *. rewrite !Str_app_assoc, IH. reflexivity.
Qed.

(* the Run steps *)
Inductive Stp := SInc (k : N) | SEven | SOdd (K : N) | SOver (c J : N) | SOvere (c J K : N) | STail.
Definition TRESTp : PK := [(true, 3%N); (false, 1%N); (true, 7%N); (false, 6%N)].
Definition segp (s : Stp) : PK :=
  match s with
  | SInc k => [(false, 2 * k)%N]
  | SEven => [(true, 6%N)]
  | SOdd K => [(false, 1%N); (true, 6%N); (false, 4%N); (false, 2 * K)%N]
  | SOver c J => [(false, 2 * c)%N; (false, 2 * J)%N]
  | SOvere c J K => [(false, 2 * c)%N; (false, 2 * J)%N; (true, 6%N); (false, 2 * K)%N]
  | STail => [(false, 6%N); (true, 6%N)] ++ TRESTp
  end.

Definition p4 (k : N) : N := N.shiftl 1 (2 * k).
Definition p4Z (k : N) : Z := Z.of_N (p4 k).
Lemma p4_eq k : p4 k = (4 ^ k)%N.
Proof. unfold p4. rewrite N.shiftl_1_l, N.pow_mul_r. reflexivity. Qed.
Lemma p4Z_eq k : p4Z k = (4 ^ Z.of_N k)%Z.
Proof. unfold p4Z. rewrite p4_eq, N2Z.inj_pow. reflexivity. Qed.
Record St := mkSt { sks : list N; sT : N; sv : Z; sn : N }.
Definition capb (v : Z) (n : N) : bool := (3 * v <? 2 * (p4Z (n + 1) - 1))%Z.
Definition NDvb (V : Z) (n : N) : bool :=
  (negb (V mod 4 =? 0)%Z || (negb (3 * (V / 4) + p4Z n =? 1)%Z && negb (6 * (V / 4) =? p4Z n + 2)%Z)) &&
  (negb (V mod 4 =? 3)%Z || negb (6 * (V / 4) =? p4Z n - 4)%Z).

Definition step (s : St) (x : Stp) : option St :=
  let '(mkSt ks T v n) := s in
  match x with
  | SInc k => if capb (v + Z.of_N k) n then Some (mkSt ks (T + 2 * k) (v + Z.of_N k) n) else None
  | SEven => if capb v n then Some (mkSt ks (T + 6) (4 * v) (n + 1)) else None
  | SOdd K =>
      if (1 <=? n)%N && capb v n && NDvb v n && (2 * n + 5 <=? K)%N && capb (4 * (v - 2) + Z.of_N K) (n + 1)
      then Some (mkSt ks (T + 11 + 2 * K) (4 * (v - 2) + Z.of_N K) (n + 1)) else None
  | SOver c J =>
      let a := (n - 2)%N in
      let V := (3 * Z.of_N J - 5 - p4Z (a + 2))%Z in
      if (2 <=? n)%N && (3 * (v + Z.of_N c) =? 2 * p4Z (a + 3) - 5)%Z && (2 * a + 9 <=? J)%N &&
         (J <=? p4 (a + 2))%N && (V mod 3 =? 0)%Z
      then Some (mkSt ((T + 2 * c - (4 * a + 7))%N :: ks) (4 * a + 1 + 2 * J) (V / 3) (a + 1)) else None
  | SOvere c J K =>
      let a := (n - 2)%N in
      let V := (12 * Z.of_N J - 20 + 3 * Z.of_N K - p4Z (a + 3))%Z in
      if (2 <=? n)%N && (3 * (v + Z.of_N c) =? 2 * p4Z (a + 3) - 5)%Z && (5 <=? J)%N &&
         (J <=? p4 (a + 2))%N && (2 * a + 2 <=? K)%N && (V mod 3 =? 0)%Z && capb (V / 3) (a + 2)
      then Some (mkSt ((T + 2 * c - (4 * a + 7))%N :: ks) (4 * a + 7 + 2 * J + 2 * K) (V / 3) (a + 2)) else None
  | STail => if (v mod 4 =? 0)%Z && capb (v + 3) n then Some (mkSt ks (T + 29) (64 * (v + 3) + 16) (n + 3)) else None
  end.

Fixpoint steps (s : St) (xs : list Stp) : option St :=
  match xs with [] => Some s | x :: xs => match step s x with Some s' => steps s' xs | None => None end end.
Definition segs (xs : list Stp) : PK := concat (map segp xs).

Definition RunN (s0 : St) (seg : list Sym) (s : St) : Prop :=
  Run (map N.to_nat (sks s0)) (N.to_nat (sT s0)) (sv s0) (N.to_nat (sn s0)) seg
      (map N.to_nat (sks s)) (N.to_nat (sT s)) (sv s) (N.to_nat (sn s)).

Lemma zpow_nat n : (4 ^ Z.of_nat (N.to_nat n) = 4 ^ Z.of_N n)%Z.
Proof. rewrite N_nat_Z. reflexivity. Qed.
Lemma capb_cap v n m : m = N.to_nat n -> capb v n = true -> cap v m.
Proof.
  intros -> H. unfold capb, cap in *. rewrite p4Z_eq in H. apply Z.ltb_lt in H.
  replace (Z.of_nat (S (N.to_nat n))) with (Z.of_N (n + 1)) by lia. exact H.
Qed.
Lemma NDvb_NDv V n : NDvb V n = true -> GapStep.NDv V (N.to_nat n).
Proof.
  unfold NDvb, GapStep.NDv. rewrite zpow_nat, p4Z_eq. intros H.
  apply andb_prop in H as [H1 H2]. split.
  - intros Hm. apply Z.eqb_eq in Hm. rewrite Hm in H1. cbn in H1.
    apply andb_prop in H1 as [Ha Hb]. apply negb_true_iff, Z.eqb_neq in Ha, Hb. tauto.
  - intros Hm. apply Z.eqb_eq in Hm. rewrite Hm in H2. cbn in H2. apply negb_true_iff, Z.eqb_neq in H2. exact H2.
Qed.
Lemma pow4 m : N.to_nat (4 ^ m) = 4 ^ N.to_nat m.
Proof. rewrite N2Nat.inj_pow. reflexivity. Qed.

Lemma lp_zeros k : lp [(false, k)] = [S0]^^(N.to_nat k).
Proof. cbn. apply app_nil_r. Qed.

Opaque N.mul N.add N.sub N.pow Z.mul Z.add Z.sub Z.pow.
Lemma step_sound s0 seg s x s' : RunN s0 seg s -> step s x = Some s' -> RunN s0 (seg ++ lp (segp x)) s'.
Proof.
  destruct s as [ks T v n]. unfold RunN. cbn [sks sT sv sn].
  intros HR H. destruct x; cbn [step] in H; rewrite ?p4Z_eq, ?p4_eq in H.
  - destruct (capb (v + Z.of_N k) n) eqn:C; [|discriminate]. injection H as <-. cbn [sks sT sv sn segp].
    rewrite lp_zeros. replace (N.to_nat (2 * k)) with (2 * N.to_nat k) by lia.
    replace (N.to_nat (T + 2 * k)) with (N.to_nat T + 2 * N.to_nat k) by lia.
    replace (v + Z.of_N k)%Z with (v + Z.of_nat (N.to_nat k))%Z in * by lia.
    apply R_inc; [exact HR|]. eapply capb_cap; [reflexivity|]. exact C.
  - destruct (capb v n) eqn:C; [|discriminate]. injection H as <-. cbn [sks sT sv sn segp lp].
    rewrite app_nil_r. replace (N.to_nat (T + 6)) with (N.to_nat T + 6) by lia.
    replace (N.to_nat (n + 1)) with (S (N.to_nat n)) by lia.
    apply R_even; [exact HR|]. eapply capb_cap; [reflexivity|exact C].
  - destruct ((1 <=? n)%N && capb v n && NDvb v n && (2 * n + 5 <=? K)%N && capb (4 * (v - 2) + Z.of_N K) (n + 1))
      eqn:C; [|discriminate]. injection H as <-.
    apply andb_prop in C as [C C5]. apply andb_prop in C as [C C4]. apply andb_prop in C as [C C3].
    apply andb_prop in C as [C1 C2]. apply N.leb_le in C1, C4. cbn [sks sT sv sn segp lp].
    replace ([sb false]^^N.to_nat 1 ++ [sb true]^^N.to_nat 6 ++ [sb false]^^N.to_nat 4 ++ [sb false]^^N.to_nat (2 * K) ++ [])
      with ([S0;S1;S1;S1;S1;S1;S1;S0;S0;S0;S0] ++ [S0]^^(2 * N.to_nat K))
      by (rewrite app_nil_r; replace (N.to_nat (2 * K)) with (2 * N.to_nat K) by lia; reflexivity).
    replace (N.to_nat (T + 11 + 2 * K)) with (N.to_nat T + 11 + 2 * N.to_nat K) by lia.
    replace (N.to_nat (n + 1)) with (S (N.to_nat n)) by lia.
    replace (4 * (v - 2) + Z.of_N K)%Z with (4 * (v - 2) + Z.of_nat (N.to_nat K))%Z in * by lia.
    apply R_odd; [exact HR | lia | eapply capb_cap; [reflexivity|exact C2] | apply NDvb_NDv; exact C3 | lia |].
    eapply capb_cap; [|exact C5]. lia.
  - set (a := (n - 2)%N) in H. set (V := (3 * Z.of_N J - 5 - 4 ^ Z.of_N (a + 2))%Z) in H.
    destruct ((2 <=? n)%N && (3 * (v + Z.of_N c) =? 2 * 4 ^ Z.of_N (a + 3) - 5)%Z && (2 * a + 9 <=? J)%N &&
         (J <=? 4 ^ (a + 2))%N && (V mod 3 =? 0)%Z) eqn:C; [|discriminate]. injection H as <-.
    apply andb_prop in C as [C C5]. apply andb_prop in C as [C C4]. apply andb_prop in C as [C C3].
    apply andb_prop in C as [C1 C2]. apply N.leb_le in C1, C3, C4. apply Z.eqb_eq in C2, C5.
    cbn [sks sT sv sn segp lp map]. rewrite app_nil_r.
    replace (N.to_nat n) with (S (S (N.to_nat a))) in HR by lia.
    replace (N.to_nat (2 * c)) with (2 * N.to_nat c) by lia. replace (N.to_nat (2 * J)) with (2 * N.to_nat J) by lia.
    replace (N.to_nat (T + 2 * c - (4 * a + 7))) with (N.to_nat T + 2 * N.to_nat c - (4 * N.to_nat a + 7)) by lia.
    replace (N.to_nat (4 * a + 1 + 2 * J)) with (4 * N.to_nat a + 1 + 2 * N.to_nat J) by lia.
    replace (N.to_nat (a + 1)) with (S (N.to_nat a)) by lia.
    apply R_over with (v1 := v); [exact HR | | lia | | ].
    + replace (Z.of_nat (S (S (S (N.to_nat a))))) with (Z.of_N (a + 3)) by lia. rewrite N_nat_Z. exact C2.
    + replace (4 ^ S (S (N.to_nat a))) with (N.to_nat (4 ^ (a + 2))) by (rewrite pow4; f_equal; lia). lia.
    + replace (Z.of_nat (S (S (N.to_nat a)))) with (Z.of_N (a + 2)) by lia. rewrite N_nat_Z.
      fold V. pose proof (Z.div_mod V 3 ltac:(lia)). lia.
  - set (a := (n - 2)%N) in H. set (V := (12 * Z.of_N J - 20 + 3 * Z.of_N K - 4 ^ Z.of_N (a + 3))%Z) in H.
    destruct ((2 <=? n)%N && (3 * (v + Z.of_N c) =? 2 * 4 ^ Z.of_N (a + 3) - 5)%Z && (5 <=? J)%N &&
         (J <=? 4 ^ (a + 2))%N && (2 * a + 2 <=? K)%N && (V mod 3 =? 0)%Z && capb (V / 3) (a + 2)) eqn:C;
      [|discriminate]. injection H as <-.
    apply andb_prop in C as [C C7]. apply andb_prop in C as [C C6]. apply andb_prop in C as [C C5].
    apply andb_prop in C as [C C4]. apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
    apply N.leb_le in C1, C3, C4, C5. apply Z.eqb_eq in C2, C6.
    cbn [sks sT sv sn segp lp map]. rewrite app_nil_r.
    replace (N.to_nat n) with (S (S (N.to_nat a))) in HR by lia.
    replace (N.to_nat (2 * c)) with (2 * N.to_nat c) by lia. replace (N.to_nat (2 * J)) with (2 * N.to_nat J) by lia.
    replace (N.to_nat (2 * K)) with (2 * N.to_nat K) by lia.
    change ([sb true]^^N.to_nat 6) with [S1;S1;S1;S1;S1;S1].
    replace (N.to_nat (T + 2 * c - (4 * a + 7))) with (N.to_nat T + 2 * N.to_nat c - (4 * N.to_nat a + 7)) by lia.
    replace (N.to_nat (4 * a + 7 + 2 * J + 2 * K)) with (4 * N.to_nat a + 7 + 2 * N.to_nat J + 2 * N.to_nat K) by lia.
    replace (N.to_nat (a + 2)) with (S (S (N.to_nat a))) by lia.
    apply R_overe with (v1 := v); [exact HR | | lia | | lia | | ].
    + replace (Z.of_nat (S (S (S (N.to_nat a))))) with (Z.of_N (a + 3)) by lia. rewrite N_nat_Z. exact C2.
    + replace (4 ^ S (S (N.to_nat a))) with (N.to_nat (4 ^ (a + 2))) by (rewrite pow4; f_equal; lia). lia.
    + replace (Z.of_nat (S (S (S (N.to_nat a))))) with (Z.of_N (a + 3)) by lia. rewrite !N_nat_Z.
      fold V. pose proof (Z.div_mod V 3 ltac:(lia)). lia.
    + eapply capb_cap; [|exact C7]. lia.
  - destruct ((v mod 4 =? 0)%Z && capb (v + 3) n) eqn:C; [|discriminate]. injection H as <-.
    apply andb_prop in C as [C1 C2]. apply Z.eqb_eq in C1. cbn [sks sT sv sn segp lp app TRESTp].
    replace (N.to_nat (T + 29)) with (N.to_nat T + 29) by lia.
    replace (N.to_nat (n + 3)) with (N.to_nat n + 3) by lia.
    replace ([sb false]^^N.to_nat 6 ++ [sb true]^^N.to_nat 6 ++ [sb true]^^N.to_nat 3 ++ [sb false]^^N.to_nat 1 ++
             [sb true]^^N.to_nat 7 ++ [sb false]^^N.to_nat 6 ++ []) with
            ([S0;S0;S0;S0;S0;S0] ++ [S1;S1;S1;S1;S1;S1] ++ TailC.TREST) by reflexivity.
    apply R_tail; [exact HR | exact C1 | eapply capb_cap; [reflexivity|exact C2]].
Qed.

Transparent N.mul N.add N.sub N.pow Z.mul Z.add Z.sub Z.pow.
Lemma steps_sound xs s0 seg s s' : RunN s0 seg s -> steps s xs = Some s' -> RunN s0 (seg ++ lp (segs xs)) s'.
Proof.
  revert seg s. induction xs as [|x xs IH]; intros seg s HR H; cbn [steps] in H.
  - injection H as <-. unfold segs. cbn. rewrite app_nil_r. exact HR.
  - destruct (step s x) as [s1|] eqn:E; [|discriminate].
    pose proof (step_sound _ _ _ _ _ HR E) as H1. specialize (IH _ _ H1 H).
    unfold segs in *. cbn [map concat]. rewrite lp_app, app_assoc. exact IH.
Qed.

(* the new packet *)
Fixpoint KSn (m : nat) (x : N) : list N :=
  match m with
  | O => []
  | S O => [(x + 12)%N]
  | S m' => KSn m' (2 * p4 (N.of_nat m) - 3 * N.of_nat m - 8)%N ++ [(x + 3 * N.of_nat m + 9)%N]
  end.
Fixpoint Z2n (m : nat) : N :=
  match m with O => 0%N | S O => 12%N | S m' => (2 * p4 (N.of_nat m) + Z2n m')%N end.
Fixpoint S3Bp (ks : list N) : PK :=
  match ks with [] => [] | k :: ks => S3Bp ks ++ [(false, k); (true, 6%N)] end.
Definition TXp : PK := [(true, 9%N); (false, 1%N); (true, 7%N)].

Lemma KSn_KS m x : map N.to_nat (KSn m x) = KS m (N.to_nat x).
Proof.
  revert x. induction m as [|m IH]; intros x; [reflexivity|].
  destruct m as [|m'].
  - cbn. f_equal. lia.
  - change (KSn (S (S m')) x) with (KSn (S m') (2 * p4 (N.of_nat (S (S m'))) - 3 * N.of_nat (S (S m')) - 8)%N ++
      [(x + 3 * N.of_nat (S (S m')) + 9)%N]).
    change (KS (S (S m')) (N.to_nat x)) with (KS (S m') (2 * 4 ^ (S (S m')) - 3 * (S (S m')) - 8) ++
      [N.to_nat x + 3 * (S (S m')) + 9]).
    rewrite map_app, IH, p4_eq. cbn [map]. f_equal.
    + f_equal. rewrite N2Nat.inj_sub, N2Nat.inj_sub, N2Nat.inj_mul, N2Nat.inj_mul, pow4, !Nat2N.id. reflexivity.
    + f_equal. lia.
Qed.
Lemma Z2n_Z2 m : N.to_nat (Z2n m) = Z2 m.
Proof.
  induction m as [|m IH]; [reflexivity|]. destruct m as [|m']; [reflexivity|].
  change (Z2n (S (S m'))) with (2 * p4 (N.of_nat (S (S m'))) + Z2n (S m'))%N. rewrite p4_eq.
  change (Z2 (S (S m'))) with (2 * 4 ^ (S (S m')) + Z2 (S m')).
  rewrite N2Nat.inj_add, N2Nat.inj_mul, pow4, Nat2N.id, IH. reflexivity.
Qed.
Lemma S3Bp_lp ks : lp (S3Bp ks) = S3B (map N.to_nat ks).
Proof.
  induction ks as [|k ks IH]; [reflexivity|]. cbn [S3Bp S3B map]. rewrite lp_app, IH. cbn [lp].
  rewrite app_nil_r. reflexivity.
Qed.

Lemma norm_lp_tp p r : tp (norm p) r = tp p r.
Proof. unfold tp. rewrite norm_lp. reflexivity. Qed.
Lemma map_removelast' {A B} (f : A -> B) l : map f (removelast l) = removelast (map f l).
Proof. induction l as [|a [|b l] IH]; [reflexivity|reflexivity|]. cbn [removelast map] in *. rewrite IH. reflexivity. Qed.

Definition start : St := mkSt [] 70 5712 6.

Definition chk_round (W : PK) (xs : list Stp) (c : N) : option PK :=
  match steps start xs with
  | None => None
  | Some (mkSt ks T v n) =>
    let pre := [(false, 6%N)] ++ segs xs ++ [(false, 2 * c)%N; (false, Z2n (N.to_nat n)); (false, 8%N)] in
    match dropp (norm pre) (canon W) with
    | None => None
    | Some Rr =>
      if (1 <=? n)%N && (3 * (v + Z.of_N c) =? 2 * p4Z (n + 1) - 5)%Z then
        let X := (T + 2 * c - (7 * n + 8))%N in
        match rev ks with
        | [] => if (43 <=? X + 3 * n)%N then
                  Some (canon ([(false, X + 3 * n - 43)%N; (true, 6%N)] ++ S3Bp (removelast (KSn (N.to_nat n) X)) ++
                               [(false, 6%N)] ++ TXp ++ Rr))
                else None
        | kl :: rks0 => if (52 <=? kl)%N then
                  Some (canon ([(false, kl - 52)%N; (true, 6%N)] ++ S3Bp (KSn (N.to_nat n) X ++ rev rks0) ++
                               [(false, 6%N)] ++ TXp ++ Rr))
                else None
        end
      else None
    end
  end.

Lemma lp_pre xs c m r :
  tp ([(false, 6%N)] ++ segs xs ++ [(false, 2 * c)%N; (false, Z2n m); (false, 8%N)]) r =
  [S0;S0;S0;S0;S0;S0] *> lp (segs xs) *> [S0]^^(2 * N.to_nat c) *> [S0]^^(Z2 m) *> [S0;S0;S0;S0;S0;S0;S0;S0] *> r.
Proof.
  unfold tp. rewrite !lp_app, !Str_app_assoc. cbn [lp]. rewrite !Str_app_assoc, Z2n_Z2.
  replace (N.to_nat (2 * c)) with (2 * N.to_nat c) by lia. reflexivity.
Qed.
Lemma lp_out k ks Rr r :
  tp ((false, k) :: (true, 6%N) :: S3Bp ks ++ (false, 6%N) :: (true, 9%N) :: (false, 1%N) :: (true, 7%N) :: Rr) r =
  [S0]^^(N.to_nat k) *> [S1;S1;S1;S1;S1;S1] *> S3B (map N.to_nat ks) *> [S0;S0;S0;S0;S0;S0] *> TX *> tp Rr r.
Proof.
  unfold tp. cbn [lp]. rewrite lp_app, !Str_app_assoc, S3Bp_lp. cbn [lp]. rewrite !Str_app_assoc. reflexivity.
Qed.

Opaque N.mul N.add N.sub N.pow Z.mul Z.add Z.sub Z.pow.
Theorem chk_round_sound W xs c W' : chk_round W xs c = Some W' ->
  RS (tp W (const S0)) -->* RS (tp W' (const S0)).
Proof.
  unfold chk_round. destruct (steps start xs) as [[ks T v n]|] eqn:Es; [|discriminate].
  assert (HR : RunN start (lp (segs xs)) (mkSt ks T v n)).
  { change (lp (segs xs)) with ([] ++ lp (segs xs)). eapply steps_sound; [|exact Es]. apply R_nil. }
  unfold RunN in HR. cbn [sks sT sv sn start map] in HR.
  change (N.to_nat 70) with 70 in HR. change (N.to_nat 6) with 6 in HR.
  destruct (dropp _ (canon W)) as [Rr|] eqn:Ed; [|discriminate].
  apply dropp_sound in Ed. rewrite norm_lp_tp in Ed.
  destruct ((1 <=? n)%N && _) eqn:C; [|discriminate].
  apply andb_prop in C as [C1 C2]. apply N.leb_le in C1. apply Z.eqb_eq in C2. rewrite p4Z_eq in C2.
  rewrite <- canon_tp, Ed, lp_pre.
  assert (Hv : (3 * (v + Z.of_nat (N.to_nat c)) = 2 * 4 ^ Z.of_nat (S (N.to_nat n)) - 5)%Z).
  { replace (Z.of_nat (S (N.to_nat n))) with (Z.of_N (n + 1)) by lia. rewrite N_nat_Z. exact C2. }
  destruct (rev ks) as [|kl rks0] eqn:Er.
  - destruct (43 <=? _)%N eqn:C3; [|discriminate]. apply N.leb_le in C3. intros H. injection H as <-.
    apply (f_equal (@rev _)) in Er. rewrite rev_involutive in Er. subst ks. cbn [map rev] in HR.
    rewrite canon_tp, lp_out, map_removelast', KSn_KS.
    replace (N.to_nat (T + 2 * c - (7 * n + 8))) with (N.to_nat T + 2 * N.to_nat c - (7 * N.to_nat n + 8)) by lia.
    replace (N.to_nat (T + 2 * c - (7 * n + 8) + 3 * n - 43))
      with (N.to_nat T + 2 * N.to_nat c - (7 * N.to_nat n + 8) + 3 * N.to_nat n - 43) by lia.
    apply (round_peak _ _ _ _ _ _ HR); lia || exact Hv.
  - destruct (52 <=? kl)%N eqn:C3; [|discriminate]. apply N.leb_le in C3. intros H. injection H as <-.
    apply (f_equal (@rev _)) in Er. rewrite rev_involutive in Er. cbn [rev] in Er. subst ks.
    rewrite map_app in HR. cbn [map] in HR.
    rewrite canon_tp, lp_out, map_app, KSn_KS.
    replace (N.to_nat (T + 2 * c - (7 * n + 8))) with (N.to_nat T + 2 * N.to_nat c - (7 * N.to_nat n + 8)) by lia.
    replace (N.to_nat (kl - 52)) with (N.to_nat kl - 52) by lia.
    apply (round _ _ _ _ _ _ _ _ HR); lia || exact Hv.
Qed.

Transparent N.mul N.add N.sub N.pow Z.mul Z.add Z.sub Z.pow.
Fixpoint chk_chain (W : PK) (cs : list (list Stp * N)) : option PK :=
  match cs with
  | [] => Some W
  | (xs, c) :: cs => match chk_round W xs c with Some W' => chk_chain W' cs | None => None end
  end.

Theorem chk_chain_sound cs W W' : chk_chain W cs = Some W' -> RS (tp W (const S0)) -->* RS (tp W' (const S0)).
Proof.
  revert W. induction cs as [|[xs c] cs IH]; intros W H; cbn [chk_chain] in H.
  - injection H as <-. apply evstep_refl.
  - destruct (chk_round W xs c) as [W1|] eqn:E; [|discriminate].
    eapply evstep_trans; [apply (chk_round_sound _ _ _ _ E) | apply IH; exact H].
Qed.

(* from blank tape: the ritual writes the first restart, with an empty packet *)
Theorem from_blank cs W' : chk_chain [] cs = Some W' -> c0 -->* RS (tp W' (const S0)).
Proof.
  intros H. eapply evstep_trans; [|apply (chk_chain_sound _ _ _ H)].
  unfold tp. cbn [lp Str_app]. pose proof (ritual (const S0)) as Hr. rewrite zeros_inf in Hr. exact Hr.
Qed.


Definition cells (p : PK) : N := fold_right (fun bk s => (snd bk + s)%N) 0%N p.

Definition good0 (B : N) (cs : list (list Stp * N)) : bool :=
  match chk_chain [] cs with Some W => (B <=? cells W)%N | None => false end.
Lemma good0_reach B cs : good0 B cs = true -> exists W, c0 -->* RS (tp W (const S0)) /\ (B <= cells W)%N.
Proof.
  unfold good0. destruct (chk_chain [] cs) as [W|] eqn:E; [|discriminate].
  intros G. exists W. split; [exact (from_blank _ _ E) | apply N.leb_le; exact G].
Qed.

(* compact certificates: L j m stands for the m steps SInc (4^i - 1); SEven with i = j, j-1, ... *)
Inductive Cs := C (x : Stp) | L (j m : N).
Fixpoint lad (j : N) (m : nat) : list Stp :=
  match m with O => [] | S m => SInc (p4 j - 1) :: SEven :: lad (j - 1) m end.
Definition exp1 (x : Cs) : list Stp := match x with C x => [x] | L j m => lad j (N.to_nat m) end.
Definition expand (cs : list (list Cs * N)) : list (list Stp * N) :=
  map (fun '(xs, c) => (concat (map exp1 xs), c)) cs.
Definition good (B : N) (cs : list (list Cs * N)) : bool := good0 B (expand cs).
Lemma good_reach B cs : good B cs = true -> exists W, c0 -->* RS (tp W (const S0)) /\ (B <= cells W)%N.
Proof. apply good0_reach. Qed.
Print Assumptions good_reach.

End Chain.
