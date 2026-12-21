(** The simulator with level macros and jumps, its soundness, and the run from blank tape. *)
From Coq Require Import Lists.List Arith PArith NArith ZArith Lia Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 H172044CSim H172044CMac H172044CZone H172044CJump.
Set Default Goal Selector "!".

(** ** One phase for the runs (port of [canonL] in lean/Run.lean) *)

Definition is1 (s : Sym) : bool := match s with S1 => true | S0 => false end.
Definition is0 (s : Sym) : bool := match s with S0 => true | S1 => false end.

Lemma is1_eq : forall s, is1 s = true -> s = 1. Proof. destruct s; simpl; intro H; congruence. Qed.
Lemma is0_eq : forall s, is0 s = true -> s = 0. Proof. destruct s; simpl; intro H; congruence. Qed.

Definition cbit (s : Sym) (out : list item) : list item :=
  match s, out with
  | S1, Bit S1 :: Bit S0 :: Run w m :: rest => if weqb w W then Run W (m + 1) :: rest else Bit s :: out
  | S1, Bit S1 :: Bit S0 :: Bit S1 :: Bit S1 :: Bit S0 :: rest => pushRun W 2 rest
  | _, _ => Bit s :: out
  end.

Lemma den_cbit : forall s out t, den (cbit s out) t = s >> den out t.
Proof.
  intros s out t. unfold cbit.
  destruct s; [reflexivity|].
  destruct out as [|[[]|] [|[[]|] [|[[]|w m] rest]]]; try reflexivity.
  - (* 1 1 0 1 1 0 *)
    destruct rest as [|[[]|] [|[[]|] [|[[]|] rest]]]; try reflexivity.
    rewrite den_pushRun. reflexivity.
  - destruct (weqb w W) eqn:E; [|reflexivity].
    apply weqb_eq in E. subst w. simpl den. rewrite Pos2Nat.inj_add, Nat.add_comm. reflexivity.
Qed.

Fixpoint crun (n : positive) (out : list item) : list item :=
  match out with
  | Bit S1 :: Bit S1 :: Bit S0 :: rest => crun (n + 1) rest
  | Run w m :: rest => if weqb w W then Run W (n + m) :: rest else Run W n :: out
  | _ => Run W n :: out
  end.

Lemma den_crun : forall out n t, den (crun n out) t = W ^^ Pos.to_nat n *> den out t.
Proof.
  fix IH 1. intros out n t.
  destruct out as [|[[]|w m] rest]; try reflexivity.
  - destruct rest as [|[[]|] [|[[]|] rest]]; try reflexivity.
    simpl crun. rewrite IH. rewrite Pos2Nat.inj_add, lpow_add, Str_app_assoc. reflexivity.
  - simpl crun. destruct (weqb w W) eqn:E; [|reflexivity].
    apply weqb_eq in E. subst w. simpl. rewrite Pos2Nat.inj_add, lpow_add, Str_app_assoc. reflexivity.
Qed.

Definition crun0 (n : N) (out : list item) : list item :=
  match n with N0 => out | Npos p => crun p out end.

Lemma den_crun0 : forall n out t, den (crun0 n out) t = W ^^ N.to_nat n *> den out t.
Proof. intros [|p] out t; [reflexivity|]. apply den_crun. Qed.

Definition W110 : list Sym := [0;1;1].
Definition W101 : list Sym := [1;0;1].

Lemma rotg : forall (x y : list Sym) m (s : side), (x ++ y) ^^ S m *> s = x *> (y ++ x) ^^ m *> y *> s.
Proof.
  intros x y m. induction m as [|m IH]; intros s.
  - simpl lpow. rewrite app_nil_r, Str_app_assoc. reflexivity.
  - change ((x ++ y) ^^ S (S m)) with ((x ++ y) ++ (x ++ y) ^^ S m).
    rewrite Str_app_assoc, IH, !Str_app_assoc.
    change ((y ++ x) ^^ S m) with ((y ++ x) ++ (y ++ x) ^^ m).
    rewrite !Str_app_assoc. reflexivity.
Qed.

Lemma rot110 : forall m (s : side), W110 ^^ S m *> s = 0 >> W ^^ m *> 1 >> 1 >> s.
Proof. intros m s. change W110 with ([0] ++ [1;1]). rewrite rotg. reflexivity. Qed.

Lemma rot101 : forall m (s : side), W101 ^^ S m *> s = 1 >> 0 >> W ^^ m *> 1 >> s.
Proof. intros m s. change W101 with ([1;0] ++ [1]). rewrite rotg. reflexivity. Qed.

Definition emit (x : item) (out : list item) : list item :=
  match x with
  | Bit s => cbit s out
  | Run w n =>
    if weqb w W then crun n out
    else if weqb w W110 then cbit 0 (crun0 (Npos n - 1) (cbit 1 (cbit 1 out)))
    else if weqb w W101 then cbit 1 (cbit 0 (crun0 (Npos n - 1) (cbit 1 out)))
    else Run w n :: out
  end.

Lemma pos_pred_N : forall p, Pos.to_nat p = S (N.to_nat (Npos p - 1)).
Proof. intros p. lia. Qed.

Lemma den_emit : forall x out t, den (emit x out) t = den [x] (den out t).
Proof.
  intros [s|w n] out t; cbn [emit].
  - apply den_cbit.
  - destruct (weqb w W) eqn:E1; [apply weqb_eq in E1; subst w; apply den_crun|].
    destruct (weqb w W110) eqn:E2.
    + apply weqb_eq in E2. subst w.
      rewrite den_cbit, den_crun0, den_cbit, den_cbit. simpl den. rewrite pos_pred_N, rot110. reflexivity.
    + destruct (weqb w W101) eqn:E3; [|reflexivity].
      apply weqb_eq in E3. subst w.
      rewrite den_cbit, den_cbit, den_crun0, den_cbit. simpl den. rewrite pos_pred_N, rot101. reflexivity.
Qed.

Fixpoint canonL (s : list item) : list item :=
  match s with [] => [] | x :: s' => emit x (canonL s') end.

Lemma den_canonL : forall s t, den (canonL s) t = den s t.
Proof.
  induction s as [|x s IH]; intros t; [reflexivity|].
  simpl canonL. rewrite den_emit, IH. destruct x; reflexivity.
Qed.

(** ** Reading and writing a zone *)

Definition wrun (n : N) (rest : list item) : list item :=
  match n with N0 => rest | Npos p => Run W p :: rest end.

Lemma den_wrun : forall n rest t, den (wrun n rest) t = W ^^ N.to_nat n *> den rest t.
Proof. intros [|p] rest t; reflexivity. Qed.

Fixpoint encLv (lv : list (bool * N)) (rest : list item) : list item :=
  match lv with
  | [] => rest
  | (b, n) :: r => Bit 1 :: Bit (nb b) :: wrun n (encLv r rest)
  end.

Definition encZone (n0 : N) (lv : list (bool * N)) (rest : list item) : list item :=
  Bit 0 :: wrun n0 (encLv lv rest).

Lemma den_encLv : forall lv rest t, den (encLv lv rest) t = lvT lv (den rest t).
Proof.
  induction lv as [|[b n] r IH]; intros rest t; [reflexivity|].
  simpl. rewrite den_wrun, IH. reflexivity.
Qed.

Lemma den_encZone : forall n0 lv rest t, den (encZone n0 lv rest) t = zoneT n0 lv (den rest t).
Proof. intros. unfold encZone, zoneT. simpl. rewrite den_wrun, den_encLv. reflexivity. Qed.

(** Untrusted: the parse is checked by encoding it again. *)
Fixpoint parseLv (s : list item) : list (bool * N) * list item :=
  match s with
  | Bit S1 :: Bit x :: Run w n :: s' =>
    if andb (weqb w W) (Pos.leb 7 n) then
      let p := parseLv s' in ((is0 x, Npos n) :: fst p, snd p)
    else ([], s)
  | _ => ([], s)
  end.

Definition parseZone (s : list item) : option (N * (list (bool * N) * list item)) :=
  match s with
  | Bit S0 :: Run w n0 :: s' => if weqb w W then Some (Npos n0, parseLv s') else None
  | _ => None
  end.

Fixpoint toNaux (b : bool) (n : N) (lv : list (bool * N)) : list (bool * N) * N :=
  match lv with
  | [] => ([], (n + b2n b)%N)
  | (b', n') :: r => let p := toNaux b' n' r in ((b', (n + b2n b - b2n b')%N) :: fst p, snd p)
  end.

Definition toN (n0 : N) (lv : list (bool * N)) : list (bool * N) * N :=
  match lv with
  | [] => ([], 0%N)
  | (b1, n1) :: r => let p := toNaux b1 n1 r in ((b1, (n0 - b2n b1)%N) :: fst p, snd p)
  end.

Fixpoint chooseAux (ps : list (bool * N)) (pw blow : N) (lim : option N) : N :=
  match ps with
  | [] =>
    let v0 := (pw - 1 - blow)%N in
    match lim with None => v0 | Some l => N.min v0 l end
  | (b, M) :: r =>
    if N.ltb M 6 then 0%N else
    let l := (pw * (2 * (M - 6) + b2n b + 1) - 1 - blow)%N in
    let lim' := match lim with None => Some l | Some l0 => Some (N.min l0 l) end in
    chooseAux r (2 * pw) (blow + b2n b * pw) lim'
  end.

Definition chooseV (ps : list (bool * N)) : N :=
  match ps with [] => 0%N | (b, _) :: r => chooseAux r 2 (b2n b) None end.

(** Equality of stacks. *)
Definition item_eqb (x y : item) : bool :=
  match x, y with
  | Bit a, Bit b => sym_eqb a b
  | Run u m, Run v n => andb (weqb u v) (Pos.eqb m n)
  | _, _ => false
  end.

Fixpoint items_eqb (s t : list item) : bool :=
  match s, t with
  | [], [] => true
  | x :: s', y :: t' => andb (item_eqb x y) (items_eqb s' t')
  | _, _ => false
  end.

Lemma items_eqb_eq : forall s t, items_eqb s t = true -> s = t.
Proof.
  induction s as [|x s IH]; intros [|y t] H; simpl in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H. destruct H as [H1 H2]. apply IH in H2. subst t. f_equal.
  destruct x as [a|u m], y as [b|v n]; simpl in H1; try discriminate.
  - apply sym_eqb_eq in H1. subst. reflexivity.
  - apply andb_true_iff in H1. destruct H1 as [H1 H3]. apply weqb_eq in H1. apply Pos.eqb_eq in H3. subst.
    reflexivity.
Qed.

Fixpoint lv_eqb (u v : list (bool * N)) : bool :=
  match u, v with
  | [], [] => true
  | (a, m) :: u', (b, n) :: v' => andb (andb (Bool.eqb a b) (N.eqb m n)) (lv_eqb u' v')
  | _, _ => false
  end.

Lemma lv_eqb_eq : forall u v, lv_eqb u v = true -> u = v.
Proof.
  induction u as [|[a m] u IH]; intros [|[b n] v] H; simpl in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H. destruct H as [H H2]. apply andb_true_iff in H. destruct H as [H H1].
  apply Bool.eqb_prop in H. apply N.eqb_eq in H1. apply IH in H2. subst. reflexivity.
Qed.

(** At a visit, the back stack in canonical phase, and the zone [V] visits later if [jump] applies, with the
    number of steps of the [V] visits. *)
Definition tryJump (b : list item) : option (list item * N) :=
  let cb := canonL b in
  match parseZone cb with
  | None => None
  | Some (n0, (lv, rest)) =>
    let p := toN n0 lv in
    let ps := fst p in
    let top := snd p in
    let V := chooseV ps in
    let ps' := after V ps in
    if andb (andb (andb (andb (andb (andb (N.leb 8 V) (N.eqb (ovf V ps) 0)) (goodN ps' top)) (N.eqb (n0of ps) n0))
       (lv_eqb (physP ps top) lv)) (items_eqb (encZone n0 lv rest) cb)) (ntrT V ps)
    then Some (encZone (n0of ps') (physP ps' top) rest, Z.to_N (Jf V ps))
    else None
  end.

Lemma tryJump_sound : forall b b' k, tryJump b = Some (b', k) ->
  (den b 0inf) {{A}}> 0inf ->> N.to_nat k / (den b' 0inf) {{A}}> 0inf.
Proof.
  intros b b' k H. unfold tryJump in H.
  destruct (parseZone (canonL b)) as [[n0 [lv rest]]|]; [|discriminate].
  set (ps := fst (toN n0 lv)) in *. set (top := snd (toN n0 lv)) in *.
  set (V := chooseV ps) in *. clearbody ps top V.
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Ec end; [|discriminate].
  inversion H; subst b' k. clear H.
  apply andb_true_iff in Ec. destruct Ec as [Ec Ht].
  apply andb_true_iff in Ec. destruct Ec as [Ec He].
  apply andb_true_iff in Ec. destruct Ec as [Ec Hl].
  apply andb_true_iff in Ec. destruct Ec as [Ec Hn].
  apply andb_true_iff in Ec. destruct Ec as [Ec Hg].
  apply andb_true_iff in Ec. destruct Ec as [_ Hv].
  apply N.eqb_eq in Hv. apply N.eqb_eq in Hn. apply lv_eqb_eq in Hl. apply items_eqb_eq in He.
  rewrite <- (den_canonL b). rewrite <- He.
  rewrite !den_encZone. subst n0 lv. rewrite Z_N_nat, Jf_Jz.
  apply (jump ps top (den rest 0inf) V Hv Hg Ht).
Qed.

(** ** The level macros *)

Definition xrun (m : N) (b : list item) : list item :=
  match m with N0 => b | Npos p => Run X p :: b end.

Lemma den_xrun : forall m b t, den (xrun m b) t = X ^^ N.to_nat m *> den b t.
Proof. intros [|p] b t; reflexivity. Qed.

Definition predN (k : positive) : N := (Npos k - 1)%N.
Lemma predN_eq : forall k, predN k = (Npos k - 1)%N. Proof. reflexivity. Qed.
Global Opaque predN.

(** D moving left, front [1 0 (011)^k 1 ...]. *)
Definition macL (f b : list item) : option (list item * list item * N) :=
  match f with
  | Bit S1 :: Bit S0 :: Run w k :: Bit S1 :: Y =>
    if weqb w W then Some (Bit 1 :: Y, xrun (predN k) (Bit 1 :: Bit 0 :: Bit 1 :: Bit 1 :: Bit 0 :: b),
                           (5 + 3 * predN k)%N)
    else None
  | _ => None
  end.

Lemma macL_sound : forall f b f' b' k, macL f b = Some (f', b', k) ->
  sem false f b D -[ tm ]->> N.to_nat k / sem false f' b' D.
Proof.
  intros f b f' b' k H. unfold macL in H.
  destruct f as [|[[]|] [|[[]|] [|[[]|w k0] [|[[]|] Y]]]]; try discriminate.
  destruct (weqb w W) eqn:E; [|discriminate]. apply weqb_eq in E. subst w.
  assert (Ek : k = (5 + 3 * predN k0)%N) by congruence.
  assert (Ek' : N.to_nat k = (5 + 3 * N.to_nat (predN k0))%nat) by (rewrite Ek; lia).
  rewrite Ek'. clear Ek Ek'. inversion H; subst.
  unfold sem, semR. simpl den. rewrite den_xrun. simpl. rewrite predN_eq.
  rewrite pos_pred_N. apply macL_tape.
Qed.

(** C moving right, front [(100)^m 1 0 1 1 0 ...]. *)
Definition macR (f b : list item) : option (list item * list item * N) :=
  match f with
  | Run w m :: Bit S1 :: Bit S0 :: Bit S1 :: Bit S1 :: Bit S0 :: f' =>
    if weqb w X then Some (f', Bit 1 :: Bit 1 :: Run W (m + 1) :: b, (3 * Npos m + 5)%N) else None
  | Bit S1 :: Bit S0 :: Bit S1 :: Bit S1 :: Bit S0 :: f' => Some (f', Bit 1 :: Bit 1 :: Run W 1 :: b, 5%N)
  | _ => None
  end.

Lemma macR_sound : forall f b f' b' k, macR f b = Some (f', b', k) ->
  sem true f b C -[ tm ]->> N.to_nat k / sem true f' b' C.
Proof.
  intros f b f' b' k H. unfold macR in H.
  destruct f as [|[[]|w m] f]; try discriminate.
  - destruct f as [|[[]|] [|[[]|] [|[[]|] [|[[]|] f]]]]; try discriminate.
    inversion H; subst. unfold sem, semR. simpl den.
    apply (macR_tape 0).
  - destruct f as [|[[]|] [|[[]|] [|[[]|] [|[[]|] [|[[]|] f]]]]]; try discriminate.
    destruct (weqb w X) eqn:E; [|discriminate]. apply weqb_eq in E. subst w.
    assert (Ek : k = (3 * Npos m + 5)%N) by congruence.
    assert (Ek' : N.to_nat k = (3 * Pos.to_nat m + 5)%nat) by (rewrite Ek; lia).
    rewrite Ek'. clear Ek Ek'. inversion H; subst.
    unfold sem, semR. simpl den.
    rewrite Pos2Nat.inj_add. change (Pos.to_nat 1) with (S O). rewrite Nat.add_1_r.
    apply macR_tape.
Qed.

(** ** One round, counting steps *)

Record mc := MC { dir : bool; fr : list item; bk : list item; stt : Q; cnt : N }.

Definition semc (c : mc) : Q * tape := sem (dir c) (fr c) (bk c) (stt c).

(** [c'] is reached from [c] in [cnt c' - cnt c] steps. *)
Definition reach (c c' : mc) : Prop :=
  (cnt c <= cnt c')%N /\ semc c -[ tm ]->> (N.to_nat (cnt c') - N.to_nat (cnt c)) / semc c'.

Lemma reach_refl : forall c, reach c c.
Proof. intros c. split; [lia|]. rewrite Nat.sub_diag. constructor. Qed.

Lemma reach_trans : forall c1 c2 c3, reach c1 c2 -> reach c2 c3 -> reach c1 c3.
Proof.
  intros c1 c2 c3 [H1 G1] [H2 G2]. split; [lia|].
  eapply ms_trans; [exact G1|exact G2|lia].
Qed.

Lemma reach_add : forall c c' k, cnt c' = (cnt c + k)%N -> semc c -[ tm ]->> N.to_nat k / semc c' -> reach c c'.
Proof.
  intros c c' k E H. split; [lia|]. rewrite E. eapply ms_eq; [exact H|lia].
Qed.

(** The machine halts [cnt] steps after the configuration [c] was counted. *)
Definition hreach (c : mc) (n : N) : Prop :=
  (cnt c <= n)%N /\ exists ch, semc c -[ tm ]->> (N.to_nat n - N.to_nat (cnt c)) / ch /\ halted tm ch.

Lemma hreach_trans : forall c c' n, reach c c' -> hreach c' n -> hreach c n.
Proof.
  intros c c' n [H1 G1] [H2 [ch [G2 Hh]]]. split; [lia|]. exists ch. split; [|exact Hh].
  eapply ms_trans; [exact G1|exact G2|lia].
Qed.

Inductive rr := RHalt (n : N) | RNext (c : mc).

Definition isA (q : Q) : bool := match q with A => true | _ => false end.
Definition isC (q : Q) : bool := match q with C => true | _ => false end.
Definition isD (q : Q) : bool := match q with D => true | _ => false end.

(** At a visit: canonical phase, then a jump if one applies. *)
Definition atVisit (c : mc) : mc :=
  match c with
  | MC true [] b A n =>
    match tryJump b with
    | Some (b', k) => MC true [] b' A (n + k)
    | None => MC true [] (canonL b) A n
    end
  | _ => c
  end.

Lemma atVisit_sound : forall c, reach c (atVisit c).
Proof.
  intros [[] [|x f] b [] n]; try apply reach_refl.
  unfold atVisit. destruct (tryJump b) as [[b' k]|] eqn:E.
  - apply (reach_add (MC true [] b A n) (MC true [] b' A (n + k)) k eq_refl).
    unfold semc, sem, semR. simpl. apply (tryJump_sound _ _ _ E).
  - apply (reach_add (MC true [] b A n) (MC true [] (canonL b) A n) 0 ltac:(simpl; lia)). unfold semc, sem, semR. simpl. rewrite den_canonL. constructor.
Qed.

Definition macros (c : mc) : option mc :=
  match c with
  | MC false f b D n => match macL f b with Some (f', b', k) => Some (MC false f' b' D (n + k)) | None => None end
  | MC true f b C n => match macR f b with Some (f', b', k) => Some (MC true f' b' C (n + k)) | None => None end
  | _ => None
  end.

Lemma macros_sound : forall c c', macros c = Some c' -> reach c c'.
Proof.
  intros [[] f b [] n] c' H; simpl in H; try discriminate.
  - destruct (macR f b) as [[[f' b'] k]|] eqn:E; inversion H; subst.
    apply (reach_add (MC true f b C n) (MC true f' b' C (n + k)) k eq_refl). apply (macR_sound _ _ _ _ _ E).
  - destruct (macL f b) as [[[f' b'] k]|] eqn:E; inversion H; subst.
    apply (reach_add (MC false f b D n) (MC false f' b' D (n + k)) k eq_refl). apply (macL_sound _ _ _ _ _ E).
Qed.

Definition round (c : mc) : rr :=
  let c1 := atVisit c in
  match macros c1 with
  | Some c2 => RNext c2
  | None =>
    match gstep (tmd tm (dir c1)) (fr c1) (bk c1) (stt c1) with
    | Halt => RHalt (cnt c1)
    | Same f b q k => RNext (MC (dir c1) f b q (cnt c1 + k))
    | Turn f b q => RNext (MC (negb (dir c1)) f b q (cnt c1 + 1))
    end
  end.

Definition rsound (c : mc) (r : rr) : Prop :=
  match r with RHalt n => hreach c n | RNext c' => reach c c' end.

Lemma round_sound : forall c, rsound c (round c).
Proof.
  intros c. unfold round.
  pose proof (atVisit_sound c) as Hv.
  destruct (macros (atVisit c)) as [c2|] eqn:Em.
  - simpl. eapply reach_trans; [exact Hv|]. apply macros_sound. exact Em.
  - destruct (atVisit c) as [d f b q n] eqn:Ea. cbn [dir fr bk stt cnt].
    destruct (gstep (tmd tm d) f b q) as [|f' b' q' k|f' b' q'] eqn:Eg; simpl.
    + eapply hreach_trans; [exact Hv|]. split; [simpl; lia|].
      exists (semc (MC d f b q n)). split.
      * simpl. rewrite Nat.sub_diag. constructor.
      * apply (gstep_sound_halt tm _ _ _ _ Eg).
    + eapply reach_trans; [exact Hv|].
      apply (reach_add (MC d f b q n) (MC d f' b' q' (n + k)) k eq_refl). apply (gstep_sound_same tm _ _ _ _ _ _ _ _ Eg).
    + eapply reach_trans; [exact Hv|].
      apply (reach_add (MC d f b q n) (MC (negb d) f' b' q' (n + 1)) 1 eq_refl). apply (gstep_sound_turn tm _ _ _ _ _ _ _ Eg).
Qed.

(** [p] rounds. *)
Fixpoint run (p : positive) (c : mc) : rr :=
  match p with
  | xH => round c
  | xO p' => match run p' c with RHalt n => RHalt n | RNext c1 => run p' c1 end
  | xI p' =>
    match run p' c with
    | RHalt n => RHalt n
    | RNext c1 => match run p' c1 with RHalt n => RHalt n | RNext c2 => round c2 end
    end
  end.

Lemma seq_sound : forall c r, rsound c r -> forall (g : mc -> rr), (forall c1, rsound c1 (g c1)) ->
  rsound c (match r with RHalt n => RHalt n | RNext c1 => g c1 end).
Proof.
  intros c [n|c1] H g G; [exact H|].
  specialize (G c1). simpl in H. destruct (g c1) as [n|c2]; simpl in *.
  - eapply hreach_trans; [exact H|exact G].
  - eapply reach_trans; [exact H|exact G].
Qed.

Lemma run_sound : forall p c, rsound c (run p c).
Proof.
  induction p as [p IH|p IH|]; intros c; simpl.
  - apply (seq_sound c (run p c) (IH c) (fun c1 => match run p c1 with RHalt n => RHalt n | RNext c2 => round c2 end)).
    intros c1. apply (seq_sound c1 (run p c1) (IH c1) round round_sound).
  - apply (seq_sound c (run p c) (IH c) (run p) IH).
  - apply round_sound.
Qed.

Definition start : mc := MC true [] [] A 0.

Lemma semc_start : semc start = c0.
Proof. reflexivity. Qed.

(** If the run from blank tape halts with count [n], the machine halts after exactly [n] steps (the halting
    transition not counted: [halts_in] counts the steps to the halting configuration). *)
Lemma run_halts_in : forall p n, run p start = RHalt n -> halts_in tm c0 (N.to_nat n).
Proof.
  intros p n H. pose proof (run_sound p start) as G. rewrite H in G.
  destruct G as [_ [ch [G Hh]]]. rewrite semc_start in G. simpl in G.
  exists ch. split; [|exact Hh]. eapply ms_eq; [exact G|lia].
Qed.
