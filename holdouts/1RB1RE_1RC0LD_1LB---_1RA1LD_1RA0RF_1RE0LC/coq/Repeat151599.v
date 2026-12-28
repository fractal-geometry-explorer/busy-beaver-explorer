(* 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC (bbchallenge 151599) never halts.
   The repeat and its period were found by BGGBacioiuC:
   https://github.com/BGGBacioiuC/bb6-151599-returns *)
From BusyCoq Require Import Individual62 ES_v3.
Require Import Lia List String PArith.
Import ListNotations.
Open Scope positive_scope.
Open Scope sym_scope.

Definition tm := Eval compute in
  (TM_from_str "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC"%string).
Local Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Local Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

(* A word is a stack of bits, top first; xH is the bottom. Bit b is the pair b1. *)
Fixpoint left (x:positive) : side :=
  match x with
  | xH => [1;1;1;1] *> 0inf
  | xO p => 1 >> 0 >> left p
  | xI p => 1 >> 1 >> left p
  end.

Fixpoint app (x t:positive) : positive :=
  match x with
  | xH => t
  | xO p => xO (app p t)
  | xI p => xI (app p t)
  end.

(* The head enters a word in state D (q = true) or B, and leaves in E or B. *)
Inductive result := RE (x:positive) | RB (x:positive) | Fail.
Definition out (d:bool) (x:positive) := if d then RE x else RB x.

(* [closed]: the bottom is the real end of the tape. Otherwise it is unknown,
   and reading it fails. *)
Fixpoint visit (closed:bool) (f:nat) (d:bool) (x:positive) : result :=
  match f with
  | O => Fail
  | S f =>
    match x with
    | xH => if closed then if d then RE 3 else Fail else Fail
    | xO p => out d (xI p)
    | xI p =>
      match visit closed f true p with
      | Fail => Fail
      | RB u => match visit closed f true u with RE y => out d (xI y) | _ => Fail end
      | RE u =>
        if d then
          match visit closed f false u with
          | RE y => RE (xO y)
          | RB v =>
            match visit closed f true v with
            | RE y => RB (xI y)
            | RB w => match visit closed f true w with RE y => RE (xI y) | _ => Fail end
            | Fail => Fail
            end
          | Fail => Fail
          end
        else RE (xO u)
      end
    end
  end.

Definition enter (d:bool) (x:positive) (R:side) := if d then left x <{{D}} R else left x <{{B}} R.
Definition V d x r :=
  match r with
  | RE y => forall R, enter d x R -->* left y {{E}}> R
  | RB y => forall R, enter d x R -->* left y {{B}}> R
  | Fail => True
  end.
Definition ext (t:positive) r :=
  match r with RE y => RE (app y t) | RB y => RB (app y t) | Fail => Fail end.


(* the moves on one pair *)
Lemma D0 p : V true (xO p) (RE (xI p)). Proof. intro R. esx. Qed.
Lemma B0 p : V false (xO p) (RB (xI p)). Proof. intro R. esx. Qed.
Lemma Dend : V true xH (RE 3). Proof. intro R. esx. Qed.
Lemma D1 p R : left (xI p) <{{D}} R -->* left p <{{D}} (1 >> 1 >> R). Proof. esx. Qed.
Lemma B1 p R : left (xI p) <{{B}} R -->* left p <{{D}} (1 >> 0 >> R). Proof. esx. Qed.
Lemma E11 u R : left u {{E}}> (1 >> 1 >> R) -->* left u <{{B}} (1 >> 0 >> R). Proof. esx. Qed.
Lemma E10 u R : left u {{E}}> (1 >> 0 >> R) -->* left (xO u) {{E}}> R. Proof. esx. Qed.
Lemma E01 u R : left u {{E}}> (0 >> 1 >> R) -->* left (xI u) {{E}}> R. Proof. esx. Qed.
Lemma E00 u R : left u {{E}}> (0 >> 0 >> R) -->* left (xI u) {{B}}> R. Proof. esx. Qed.
Lemma B11 u R : left u {{B}}> (1 >> 1 >> R) -->* left u <{{D}} (0 >> 1 >> R). Proof. esx. Qed.
Lemma B10 u R : left u {{B}}> (1 >> 0 >> R) -->* left u <{{D}} (0 >> 0 >> R). Proof. esx. Qed.
Lemma B00 u R : left u {{B}}> (0 >> 0 >> R) -->* left u <{{D}} (0 >> 1 >> R). Proof. esx. Qed.


Ltac go := first [apply evstep_refl | eapply evstep_trans;
  [first [eassumption | match goal with H : forall R, _ -->* _ |- _ => apply H end
    | apply D1 | apply B1 | apply D0 | apply B0 | apply E11 | apply E10 | apply E01
    | apply E00 | apply B11 | apply B10 | apply B00] | go]].

Lemma visit_spec closed t : (closed = true -> t = xH) -> forall f d x,
  V d (app x t) (ext t (visit closed f d x)).
Proof.
  intros Ht. induction f as [|f IH]; intros d x; [exact I|].
  destruct x as [p|p|]; cbn [visit app].
  - pose proof (IH true p) as H. destruct (visit closed f true p) as [u|u|]; [| |exact I].
    + destruct d.
      * pose proof (IH false u) as H1. destruct (visit closed f false u) as [v|v|]; [| |exact I].
        { intro R. cbn in *. go. }
        pose proof (IH true v) as H2. destruct (visit closed f true v) as [w|w|]; [| |exact I].
        { intro R. cbn in *. go. }
        pose proof (IH true w) as H3. destruct (visit closed f true w); try exact I.
        intro R. cbn in *. go.
      * intro R. cbn in *. go.
    + pose proof (IH true u) as H1. destruct (visit closed f true u); try exact I.
      destruct d; intro R; cbn in *; go.
  - destruct d; [apply D0|apply B0].
  - destruct closed, d; try exact I. rewrite Ht by reflexivity. exact Dend.
Qed.

(* A round starts with the head in state E at the right end of the word. *)
Definition H x := x~0~0~1~1.
Definition cfg x (m:nat) := left (Nat.iter m H x) {{E}}> 0inf.

Lemma round_step x y : V true (xI x) (RE y) -> left x {{E}}> 0inf -->+ left (xI y) {{E}}> 0inf.
Proof.
  intro HV. cbn in HV.
  assert (E0 : left x {{E}}> 0inf -->+ left (xI x) <{{D}} (0 >> 1 >> 0inf)) by esx.
  eapply progress_evstep_trans; [exact E0|].
  eapply evstep_trans; [apply HV|]. apply E01.
Qed.

Lemma commute x y : V true (xI x) (RE y) -> V true (xI (H x)) (RE (y~1~0~0~1)).
Proof. intros HV R. unfold H. cbn [V enter] in *. go. Qed.

Lemma block_step m : forall x y, V true (xI x) (RE y) -> cfg x m -->+ cfg (xI y) m.
Proof.
  assert (G : forall x y, V true (xI x) (RE y) ->
    exists z, V true (xI (Nat.iter m H x)) (RE z) /\ xI z = Nat.iter m H (xI y)).
  { induction m as [|m IH]; intros x y HV; [exists y; auto|].
    destruct (IH x y HV) as [z [Hz E]]. exists (z~1~0~0~1). cbn [Nat.iter nat_rect].
    split; [exact (commute _ _ Hz)|]. unfold Nat.iter in E |- *. rewrite <- E. reflexivity. }
  intros x y HV. destruct (G x y HV) as [z [Hz E]]. unfold cfg. rewrite <- E.
  apply round_step, Hz.
Qed.

Fixpoint strip x (m:nat) := match x with p~0~0~1~1 => strip p (S m) | _ => (x,m) end.
Definition next closed '(x,m) :=
  match visit closed 3000 true (xI x) with
  | RE y => Some (strip (xI y) m)
  | _ =>
    match m with
    | O => None
    | S m =>
      match visit closed 3000 true (xI (H x)) with
      | RE y => Some (strip (xI y) m)
      | _ => None
      end
    end
  end.
Definition run closed n s :=
  Pos.iter (fun o => match o with Some s => next closed s | None => None end) (Some s) n.

Lemma iter_shift m x : Nat.iter m H (H x) = H (Nat.iter m H x).
Proof. induction m; cbn; [|unfold Nat.iter in IHm; rewrite IHm]; reflexivity. Qed.

Definition conf t k '(x,m) := cfg (app x t) (m+k).

Lemma strip_spec t k : forall n x m, (Pos.to_nat x <= n)%nat -> conf t k (strip x m) = cfg (app x t) (m+k).
Proof.
  induction n; intros x m L; [lia|].
  destruct x as [[[[p|p|]|[p|p|]|]|p|]|p|]; try reflexivity.
  cbn [strip]. rewrite IHn by lia. unfold cfg. cbn [app Nat.add Nat.iter nat_rect].
  change (left (H (Nat.iter (m+k) H (app p t))) {{E}}> 0inf =
          left (Nat.iter (m+k) H (H (app p t))) {{E}}> 0inf).
  rewrite iter_shift. reflexivity.
Qed.

Section Run.
Variables (closed:bool) (t:positive) (k:nat).
Hypothesis Ht : closed = true -> t = xH.

Lemma next_spec s s' : next closed s = Some s' -> conf t k s -->+ conf t k s'.
Proof.
  destruct s as [x m]. unfold next.
  pose proof (visit_spec closed t Ht 3000 true (xI x)) as A.
  pose proof (visit_spec closed t Ht 3000 true (xI (H x))) as B.
  assert (G : match m with O => None | S m =>
      match visit closed 3000 true (xI (H x)) with RE y => Some (strip (xI y) m) | _ => None end
    end = Some s' -> conf t k (x,m) -->+ conf t k s').
  { destruct m as [|m]; [discriminate|].
    destruct (visit closed 3000 true (xI (H x))) as [y| |]; try discriminate.
    intro E; apply (f_equal (fun o => match o with Some a => a | None => s' end)) in E; cbv beta iota in E; subst s'. rewrite (strip_spec t k _ _ _ (le_n _)).
    cbn [conf]. unfold cfg at 1. cbn [Nat.add]. change (Nat.iter (S (m+k)) H (app x t))
      with (H (Nat.iter (m+k) H (app x t))). rewrite <- iter_shift.
    apply (block_step (m+k) (H (app x t)) (app y t)). exact B. }
  destruct (visit closed 3000 true (xI x)) as [y| |]; [|exact G|exact G].
  intro E; apply (f_equal (fun o => match o with Some a => a | None => s' end)) in E; cbv beta iota in E; subst s'. rewrite (strip_spec t k _ _ _ (le_n _)).
  apply (block_step (m+k) (app x t) (app y t)). exact A.
Qed.

Lemma run_spec n s s' : run closed n s = Some s' -> conf t k s -->+ conf t k s'.
Proof.
  revert s'. unfold run. induction n as [|n IH] using Pos.peano_ind; intros s'.
  - apply next_spec.
  - rewrite Pos.iter_succ. destruct (Pos.iter _ _ n) as [s1|]; [|discriminate].
    intro E. eapply progress_trans; [apply IH; reflexivity|apply next_spec, E].
Qed.
End Run.

Fixpoint top n x :=
  match n, x with
  | S n, xI p => xI (top n p)
  | S n, xO p => xO (top n p)
  | _, _ => xH
  end.
Lemma top_spec n : forall x, exists t, x = app (top n x) t.
Proof.
  induction n; intro x; [exists x; reflexivity|].
  destruct x as [p|p|]; [| |exists xH; reflexivity];
    destruct (IHn p) as [t E]; exists t; cbn; congruence.
Qed.
Lemma app_assoc x y z : app (app x y) z = app x (app y z).
Proof. induction x; cbn; congruence. Qed.
Lemma app_end x : app x xH = x.
Proof. induction x; cbn; congruence. Qed.

(* After N rounds, keep the top w bits and none of the blocks. Another P rounds
   read nothing below them and reproduce them. *)
Definition check w N P :=
  match run true N (xH,O) with
  | None => false
  | Some (x,_) =>
    let s := top w x in
    match run false P (s,O) with
    | None => false
    | Some (y,_) => Pos.eqb (top w y) s
    end
  end.

Lemma check_spec w N P : check w N P = true -> ~ halts tm c0.
Proof.
  unfold check. destruct (run true N (xH,O)) as [[x m]|] eqn:E1; [|discriminate].
  set (s := top w x). destruct (run false P (s,O)) as [[y j]|] eqn:E2; [|discriminate].
  intro E3. apply Pos.eqb_eq in E3.
  destruct (top_spec w x) as [t Et]. fold s in Et.
  destruct (top_spec w y) as [u Eu]. rewrite E3 in Eu.
  assert (S0 : c0 -->* cfg xH 0) by (unfold cfg; esx).
  apply (run_spec true xH 0 (fun _ => eq_refl)) in E1. cbn [conf] in E1.
  rewrite (app_end x), <- plus_n_O, Et in E1.
  rewrite (halts_evstep_iff _ _ _ (evstep_trans _ _ _ _ S0 (progress_evstep _ _ _ E1))).
  apply progress_nonhalt with (P := fun c => exists t k, c = cfg (app s t) k);
    [|do 2 eexists; reflexivity].
  intros c (t' & k & ->). exists (cfg (app s (app u t')) (j+k)).
  split; [do 2 eexists; reflexivity|].
  rewrite <- app_assoc, <- Eu.
  exact (run_spec false t' k ltac:(discriminate) _ _ _ E2).
Qed.

(* About 2.3*10^10 calls of [visit]; 20 minutes with vm_compute. *)
Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (check_spec 1000 9999000 13969659).
  vm_cast_no_check (eq_refl true).
Qed.
Print Assumptions nonhalt.
