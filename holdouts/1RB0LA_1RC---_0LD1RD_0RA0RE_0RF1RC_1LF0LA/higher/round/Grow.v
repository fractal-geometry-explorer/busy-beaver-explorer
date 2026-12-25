(** * The number of full levels grows without end, from any tape

    Machine [1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA], round model of NearEnd.v.

    [levels_grow]: put any gaps, marks and staircases behind any full levels ls (none is allowed), first gap >= 11.  For
    every K there is a number q of restarts, independent of what stands there, within which K more full levels appear,
    if the round model gets through q restarts at all.  So only a walker that meets a failed condition can stop the growth.
    Walkers that reach the end of the listed gaps are absorbed there ([Emerge.Absorb]), and the levels grow all the same.
    [levels_grow_run]: the same for any given run of restarts; the tape with K more levels is one of its own tapes.
    New against Clean.v: any first gap.  From any tape the next level begins after at most 3 visits ([level_starts]).  A
    gap close to the lead gap of the level either gets that lead gap at the next visit or the one after it, or the
    walker meets an odd mark while it lacks too little and the odd step fails (2n + 5 <= K, [mark_out]).

    coqc -Q . BusyCoq NearEnd.v, Fill.v, Emerge.v, Clean.v, Grow.v (Coq 8.20.1, 40 s); grow_check.py tests random tapes. *)
From Coq Require Import ZArith Lia List Bool.
From BusyCoq Require Import NearEnd Fill Emerge Clean.
Import ListNotations.
Open Scope Z_scope.
Section Grow.
Context {A : Absorb}.

Lemma cfg_dec (a b : cfg) : {a = b} + {a <> b}.
Proof.
  assert (tok_dec : forall x y : tok, {x = y} + {x <> y}) by (decide equality; apply Z.eq_dec).
  decide equality; try apply Z.eq_dec; [apply (list_eq_dec tok_dec) | apply (list_eq_dec Z.eq_dec)].
Qed.
Lemma leaves_inv s out : leavesC s out -> dead s \/ arrived s \/ exists s', step s s' /\ s' <> s /\ leavesC s' out.
Proof.
  assert (Hc : forall d, steps s d -> d = s \/ exists s', step s s' /\ s' <> s /\ steps s' d).
  { induction 1 as [d | a b d Ha Hr IH]; [left; reflexivity|].
    destruct (cfg_dec b a) as [-> | Hne]; [exact IH|]. right. eauto. }
  intros [k T v n z t c i Hs Hc1 Hc0 Hz Hn Hn1 | k T v n z g Hs Hz Hv Hm]; destruct (Hc _ Hs) as [<- | (s' & H1 & H2 & H3)].
  - left. unfold dead; fields; lia.
  - right. right. exists s'. split; [exact H1|]. split; [exact H2|]. eapply lvC; eassumption.
  - right. left. unfold arrived. auto.
  - right. right. exists s'. split; [exact H1|]. split; [exact H2|]. eapply lvA; eassumption.
Qed.

(** a gap that the counter fills up: exact first block, and a long gap behind it *)
Lemma first_any T w n z t out : 3 <= n -> 0 <= w -> w < z / 2 -> leavesC (At [] T w n z t) out ->
  exists out', out = G (T + 2 * w - 4 * n + 1) :: out' /\ wide (B n) out'.
Proof.
  intros Hn Hw Hz Ho. destruct (Z_lt_le_dec z (2 * w + 4 * n + 10)) as [Hs|Hl]; [|apply (first_block T w n z t); auto; lia].
  apply leaves_inv in Ho as [Hd | [Hd | (s' & H1 & H2 & Ho)]].
  { destruct Hd as (_ & Hd & _). unfold At in Hd. fields. pose proof (p4lin n). pose proof (Z2_eq n). pose proof (p4s n). lia. }
  { exfalso. destruct Hd as (H1 & H2 & _). unfold At in *. fields. first [discriminate | Z.div_mod_to_equations; lia]. }
  unfold At in H1. inversion H1; subst; try (exfalso; Z.div_mod_to_equations; lia).
  cbn [app] in Ho. rewrite <- (app_nil_r [_]) in Ho. apply leaves_unframe in Ho as (o1 & -> & Ho). exists o1.
  split; [cbn [gaps map app]; f_equal; f_equal; lia|].
  apply leaves_reach in Ho as (g1 & t1 & -> & Hr); [|fields; lia | reflexivity]. unfold reach in Hr. fields. cbn [wide]. unfold B.
  match goal with H : ?V mod 3 = 0 |- _ => pose proof (Z.div_mod V 3 ltac:(lia)) end.
  pose proof (M_eq n). pose proof (p4s n). pose proof (p4lin n).
  lia.
Qed.
Lemma inc_out T w n z t out : 0 <= z -> z / 2 <= w -> leavesC (At [] T w n z t) out ->
  leavesC (At [] (T + 2 * (z / 2)) (w - z / 2) n (z mod 2) t) out.
Proof.
  intros Hz Hw Ho. destruct (Z_lt_le_dec z 2) as [Hs|Hl].
  { assert (E : z / 2 = 0) by (apply Z.div_small; lia). rewrite E, Z.mod_small by lia. replace (T + 2 * 0) with T by lia. rewrite Z.sub_0_r. exact Ho. }
  apply leaves_inv in Ho as [Hd | [Hd | (s' & H1 & H2 & Ho)]].
  { exfalso. destruct Hd as (H1 & Hd & H3). unfold At in *. fields. pose proof (Z2_eq n). pose proof (p4pos (n + 1)). Z.div_mod_to_equations; lia. }
  { exfalso. destruct Hd as (H1 & H2 & _). unfold At in *. fields. first [discriminate | Z.div_mod_to_equations; lia]. }
  unfold At in H1. inversion H1; subst; try (exfalso; Z.div_mod_to_equations; lia).
  assert (EI : I = z / 2) by (Z.div_mod_to_equations; lia). subst I. unfold At.
  replace (M n - (w - z / 2)) with (M n - w + z / 2) by lia. replace (z mod 2) with (z - 2 * (z / 2)) by (Z.div_mod_to_equations; lia). exact Ho.
Qed.
Lemma mark_out T w n b x t out : 0 <= w -> 1 <= n -> b = 0 \/ b = 1 -> 8 * w + 100 <= x -> leavesC (At [] T w n b (G x :: t)) out ->
  (b = 1 -> 2 * n + 5 <= 4 * w + 13) /\
  leavesC (if b =? 0 then At [] (T + 6) (4 * w + 5) (n + 1) x t else At [] (T + 37 + 8 * w) 0 (n + 1) (x - 30 - 8 * w) t) out.
Proof.
  intros Hw Hn Hb Hx Ho. pose proof (M_s n). apply leaves_inv in Ho as [Hd | [Hd | (s' & H1 & H2 & Ho)]].
  { exfalso. destruct Hd as (H3 & Hd & _). unfold At in *. fields. pose proof (Z2_eq n). pose proof (p4pos (n + 1)). lia. }
  { exfalso. destruct Hd as (H1 & H2 & _). unfold At in *. fields. first [discriminate | Z.div_mod_to_equations; lia]. }
  unfold At in H1. inversion H1; subst; try (exfalso; Z.div_mod_to_equations; lia).
  - exfalso. apply H2. unfold At. f_equal; lia.
  - split; [discriminate|]. change (0 =? 0) with true. unfold At. replace (M (n + 1) - (4 * w + 5)) with (4 * (M n - w)) by lia. exact Ho.
  - change (1 =? 0) with false. unfold At.
    assert (EK : Z.min ((x - 4) / 2) (M (n + 1) - 4 * (M n - w - 2)) = 4 * w + 13) by (Z.div_mod_to_equations; lia). rewrite EK in *. split; [intros _; lia|].
    replace (T + 37 + 8 * w) with (T + 11 + 2 * (4 * w + 13)) by lia. replace (x - 30 - 8 * w) with (x - 4 - 2 * (4 * w + 13)) by lia.
    replace (M (n + 1) - 0) with (4 * (M n - w - 2) + (4 * w + 13)) by lia. exact Ho.
Qed.

Lemma stuck_end s d : (forall x, step s x -> x = s) -> steps s d -> d = s.
Proof. intros He H. induction H as [s | s a d Ha _ IH]; [reflexivity|]. rewrite (He a Ha) in IH. exact (IH He). Qed.
(** the second gap that a walker leaves is always long; if there is none, the walker was absorbed and the first is very long *)
Lemma second_wide n0 s out : 3 <= n0 -> ks s = [] -> n0 <= n s -> v s <= M (n s) -> leavesC s out ->
  exists g o, out = G g :: o /\ (wide (B n0) o \/ reach s + 2 * 4 ^ (n0 + 2) <= g).
Proof.
  intros Hn0 Hk Hn Hv Ho.
  assert (H : exists d, steps s d /\ (dead d \/ arrived d)).
  { destruct Ho as [k T1 v1 n1 z1 t1 c i Hs Hc Hc0 Hz _ Hn1 | k T1 v1 n1 z1 g Hs Hz Hv1 _]; eexists; (split; [exact Hs|]);
      [left; unfold dead; fields; lia | right; unfold arrived; auto]. }
  destruct H as (d & Hs & Hd).
  assert (HB : forall m, n0 <= m -> B n0 <= B m) by (intros m Hm; unfold B; pose proof (Z.pow_le_mono_r 4 n0 m); lia).
  induction Hs as [s | s a d Ha Hr IH].
  - destruct s as [ks0 T0 v0 n1 z0 t0]. fields. subst ks0. destruct Hd as [(H1 & H2 & H3) | Hd]; fields.
    + assert (Hd : leavesC (At [] T0 (M n1 - v0) n1 z0 t0) out) by (unfold At; replace (M n1 - (M n1 - v0)) with v0 by lia; exact Ho).
      apply dead_out in Hd as ->; [|lia|lia|lia]. do 2 eexists. split; [reflexivity|]. left.
      replace (Z.to_nat n1 - 1)%nat with (S (Z.to_nat (n1 - 2))) by lia. cbn [stairs app wide]. unfold B in *.
      replace (Z.of_nat (Z.to_nat (n1 - 2)) + 2) with n1 by lia. apply HB. lia.
    + assert (He := fun x => arrived_end _ x Hd). destruct Hd as (H1 & H2 & H3). fields. subst t0.
      destruct Ho as [k T1 v1 n2 z1 t1 c i Hs1 Hc Hc0 Hz _ Hn1 | k T1 v1 n2 z1 g Hs1 Hz Hv1 Hm]; apply (stuck_end _ _ He) in Hs1.
      * exfalso. injection Hs1 as -> -> -> -> -> _. pose proof (Z2_eq n1). pose proof (p4pos (n1 + 1)). lia.
      * injection Hs1 as -> -> -> -> ->. cbn [app gaps map]. do 2 eexists. split; [reflexivity|]. right. apply merge_big in Hm.
        unfold reach. fields. pose proof (Z.pow_le_mono_r 4 (n0 + 2) (n1 + 2)). lia.
  - assert (HR : reach s <= reach a \/ ks a <> []).
    { destruct (roomy_step (reach s) _ _ Ha ltac:(lia)) as [H _]; [unfold roomy; rewrite Hk; lia|]. unfold roomy in H.
      destruct (ks a); [left; exact H | right; discriminate]. }
    apply (leaves_step _ _ _ Ha) in Ho.
    assert (Hcase : (ks a = [] /\ n0 <= n a /\ v a <= M (n a)) \/ exists b, ks a = [b] /\ B n0 <= reach a).
    { pose proof (p4lin (n s)). destruct Ha; fields; subst k; unfold reach; fields; pose proof (M_s n ltac:(lia)); pose proof (M_4 n ltac:(lia)).
      - left. split; [reflexivity|]. lia. - left. split; [reflexivity|]. lia. - left. split; [reflexivity|]. lia. - left. split; [reflexivity|]. lia.
      - right. eexists. split; [reflexivity|]. eapply Z.le_trans; [apply (HB n), Hn|]. unfold B.
        pose proof (M_eq (n - 1)) as HM. replace (n - 1 + 1) with n in HM by lia.
        pose proof (Z.div_mod (3 * J - 5 - 4 ^ n) 3 ltac:(lia)). lia.
      - right. eexists. split; [reflexivity|]. eapply Z.le_trans; [apply (HB n), Hn|]. unfold B.
        pose proof (M_eq n). pose proof (p4s n). pose proof (Z.div_mod V 3 ltac:(lia)). lia. }
    destruct Hcase as [(H1 & H2 & H3) | (b & H1 & H2)].
    { destruct (IH H1 H2 H3 Ho Hd) as (g & o & -> & H4). exists g, o. split; [reflexivity|]. destruct HR as [HR|HR]; [|contradiction].
      destruct H4 as [H4|H4]; [left; exact H4 | right; lia]. }
    destruct a as [ks0 T0 v0 n1 z0 t0]. fields. subst ks0. rewrite <- (app_nil_r [b]) in Ho. apply leaves_unframe in Ho as (o1 & -> & Ho).
    exists b, o1. split; [reflexivity|]. left. assert (Hn1 : 0 <= n1) by (destruct (roomy_step (Z.min (reach s) 0) _ _ Ha ltac:(lia)
      ltac:(unfold roomy; rewrite Hk; lia)) as [_ H4]; exact H4).
    apply leaves_reach in Ho as (g1 & t1 & -> & Hg); [|exact Hn1 | reflexivity]. cbn [wide]. unfold reach in *. fields. lia.
Qed.

(** ** First gaps close to the lead gap of the level *)
Lemma visit_near N T0 w0 g t b : entry N w0 -> 2 * w0 - N + 15 <= g -> wide (B N) t -> visit N T0 w0 (G g :: t) b ->
  let e := w0 - (g - 11) / 2 in
  (e < 0 /\ exists R, b = odR N w0 0 R /\ wide (B N) R) \/
  (0 <= e /\ ((g - 11) mod 2 = 1 -> N <= 2 * e + 4) /\ exists R, b = G (2 * w0 - N + 6 * e + 27 + 21 * ((g - 11) mod 2)) :: R /\ wide (B N) R).
Proof.
  intros (HN & _ & Hw0 & _) Hg Ht (g' & t' & g1 & t1 & Ea & -> & _ & Ho) e. apply Ginj in Ea as [<- <-].
  destruct (Z_lt_le_dec e 0) as [He|He]; [left | right]; (split; [exact He|]).
  - apply first_any in Ho as (o & E & HW); [|lia|lia|unfold e in He; lia]. apply Ginj in E as [-> ->].
    exists o. split; [|exact HW]. unfold odR. cbn [gz gaps map app]. f_equal. f_equal. lia.
  - destruct t as [|[x|] t]; [destruct Ht | | destruct Ht]. cbn [wide] in Ht. unfold B in *.
    pose proof (p4big N HN). pose proof (p4s N).
    assert (Hb : (g - 11) mod 2 = 0 \/ (g - 11) mod 2 = 1) by (Z.div_mod_to_equations; lia).
    assert (He2 : 2 * e <= N - 3) by (unfold e; Z.div_mod_to_equations; lia).
    apply inc_out in Ho; [|lia|unfold e in He; lia]. fold e in Ho. apply mark_out in Ho as [HK Ho]; [|lia|lia|exact Hb|lia].
    split; [intros E; specialize (HK E); lia|].
    replace (2 * ((g - 11) / 2)) with (2 * w0 - 2 * e) in Ho by (unfold e; lia).
    destruct Hb as [Hb|Hb]; rewrite Hb in *; cbn [Z.eqb] in Ho.
    + apply first_block in Ho as (o & E & HW); [|lia|lia|lia]. apply Ginj in E as [-> ->]. exists o.
      split; [f_equal; f_equal; lia|]. destruct o as [|[y|] o]; cbn [wide] in *; auto; lia.
    + apply first_block in Ho as (o & E & HW); [|lia|lia|lia]. apply Ginj in E as [-> ->]. exists o.
      split; [f_equal; f_equal; lia|]. destruct o as [|[y|] o]; cbn [wide] in *; auto; lia.
Qed.
(** from any tape: after at most 3 visits the level begins *)
Lemma level_starts N T0 w0 (b : nat -> list tok) : entry N w0 -> (forall j, (j < 3)%nat -> visit N T0 w0 (b j) (b (S j))) ->
  exists s R, (s <= 3)%nat /\ b s = odR N w0 0 R /\ wide (B N) R.
Proof.
  intros He Hv. pose proof He as (HN & [q Hq] & Hw0 & Hlow).
  pose proof (Hv 0%nat ltac:(lia)) as V1. pose proof (Hv 1%nat ltac:(lia)) as V2. pose proof (Hv 2%nat ltac:(lia)) as V3. clear Hv.
  assert (Hc : exists g t, b 1%nat = G g :: t /\ 2 * w0 - N + 15 <= g /\ (wide (B N) t \/ 2 * w0 + 4 * N + 21 <= g)).
  { destruct V1 as (g & t & g1 & t1 & _ & -> & _ & Ho). do 2 eexists. split; [reflexivity|]. split.
    - apply leaves_reach in Ho as (g' & t' & E & Hr); [|unfold At; fields; lia | reflexivity]. apply Ginj in E as [<- _].
      unfold reach, At in Hr. fields. lia.
    - apply (second_wide N) in Ho as (g' & o & E & HW); [|lia | reflexivity | unfold At; fields; lia | unfold At; fields; lia].
      apply Ginj in E as [<- ->]. destruct HW as [HW|HW]; [left; exact HW | right].
      unfold reach, At in HW. fields. pose proof (p4lin (N + 2)). lia. }
  destruct Hc as (g & t & E1 & Hg & Ht). rewrite E1 in V2. destruct Ht as [Ht|Ht].
  2:{ destruct (visit_long _ _ _ _ _ _ He Ht V2) as (R & E2 & HR). exists 2%nat, R. auto. }
  destruct (visit_near _ _ _ _ _ _ He Hg Ht V2) as [(He0 & R & E2 & HR) | (He0 & Hb & R & E2 & HR)].
  { exists 2%nat, R. auto. }
  rewrite E2 in V3. apply visit_near in V3 as [(He1 & R' & E3 & HR') | (He1 & Hb1 & _)]; [| |exact He | Z.div_mod_to_equations; lia | exact HR].
  - exists 3%nat, R'. auto.
  - exfalso. Z.div_mod_to_equations; lia.
Qed.

(** ** Restarts: seen where all bits are 1, a visit is 2^(k+1) restarts *)
Lemma visit_ones ls N T0 w0 g t y : start ls -> next ls N T0 w0 -> 11 <= g ->
  cyclesA (2 ^ S (length ls)) (put ls (ones ls) (G g :: t)) y ->
  exists g1 t1, 11 <= g1 /\ y = put ls (ones ls) (G g1 :: t1) /\ visit N T0 w0 (G g :: t) (G g1 :: t1).
Proof.
  intros Hl Hn Hg Hy.
  replace (2 ^ S (length ls))%nat with (1 + (2 ^ S (length ls) - 1))%nat in Hy
    by (pose proof (Nat.pow_nonzero 2 (S (length ls)) ltac:(discriminate)); lia).
  apply cycles_split in Hy as (x & Hx & Hy).
  assert (H0 : cyclesA (2 ^ S (length ls)) (put ls (zeros ls) (G g :: t)) x).
  { replace (2 ^ S (length ls))%nat with ((2 ^ S (length ls) - 1) + 1)%nat
      by (pose proof (Nat.pow_nonzero 2 (S (length ls)) ltac:(discriminate)); lia).
    eapply cyclesA_trans; [exact (cycles_A _ _ _ (count_up ls g t Hl Hg)) | exact Hx]. }
  destruct (visit_cycles ls N T0 w0 g t x Hl Hn Hg H0) as (b & -> & Hv).
  pose proof Hn as (_ & He & _). pose proof (visit_out _ _ _ _ _ He Hv) as Hb.
  destruct b as [|[g1|] t1]; [destruct Hb | | destruct Hb]. exists g1, t1. split; [exact Hb|]. split; [|exact Hv].
  symmetry. exact (cycles_det _ _ _ _ (count_up ls g1 t1 Hl Hb) Hy).
Qed.
(* q restarts, one after the other *)
Definition run (q : nat) (p : nat -> list tok) := forall i, (i < q)%nat -> cycleA (p i) (p (S i)).
Lemma run_part q p : run q p -> forall m i, (i + m <= q)%nat -> cyclesA m (p i) (p (i + m)%nat).
Proof.
  intros H m. induction m as [|m IH]; intros i Hi; [rewrite Nat.add_0_r; constructor|].
  econstructor; [apply H; lia|]. rewrite <- Nat.add_succ_comm. apply IH. lia.
Qed.
Lemma run_of m a y : cyclesA m a y -> exists p, run m p /\ p 0%nat = a /\ p m = y.
Proof.
  induction 1 as [a | m a b c H _ (p & Hp & H0 & Hm)]; [exists (fun _ => a); split; [intros i Hi; lia | auto]|].
  exists (fun i => match i with O => a | S i => p i end). split; [|auto]. intros [|i] Hi; [rewrite H0; exact H | apply Hp; lia].
Qed.
Lemma visits_ones ls N T0 w0 q p a m : start ls -> next ls N T0 w0 -> run q p -> wide 11 a -> p 0%nat = put ls (ones ls) a ->
  (m * 2 ^ S (length ls) <= q)%nat -> exists b, b 0%nat = a /\ (forall j, (j <= m)%nat -> p (j * 2 ^ S (length ls))%nat = put ls (ones ls) (b j) /\ wide 11 (b j)) /\
  forall j, (j < m)%nat -> visit N T0 w0 (b j) (b (S j)).
Proof.
  intros Hl Hn Hp Ha H0. set (c := (2 ^ S (length ls))%nat). induction m as [|m IH]; intros Hq.
  - exists (fun _ => a). split; [reflexivity|]. split; [|intros j Hj; lia]. intros j Hj. replace j with 0%nat by lia. auto.
  - destruct (IH ltac:(lia)) as (b & Hb0 & Hb & Hv). destruct (Hb m ltac:(lia)) as [E Hw].
    pose proof (run_part q p Hp c (m * c)%nat ltac:(lia)) as HC. rewrite E in HC.
    destruct (b m) as [|[g|] t] eqn:Eb; [destruct Hw | | destruct Hw].
    destruct (visit_ones ls N T0 w0 g t _ Hl Hn Hw HC) as (g1 & t1 & Hg1 & E1 & Hc).
    exists (fun j => if (j <=? m)%nat then b j else G g1 :: t1). split; [exact Hb0|]. split.
    + intros j Hj. destruct (Nat.leb_spec j m); [apply Hb; lia|]. replace (j * c)%nat with (m * c + c)%nat by (replace j with (S m) by lia; lia). auto.
    + intros j Hj. destruct (Nat.leb_spec j m); [|lia]. destruct (Nat.leb_spec (S j) m); [apply Hv; lia|]. replace j with m by lia. rewrite Eb. exact Hc.
Qed.
Lemma visits_of N T0 w0 (b : nat -> list tok) i m : (forall j, (j < m)%nat -> visit N T0 w0 (b (j + i)%nat) (b (S (j + i)))) -> visits N T0 w0 m (b i) (b (m + i)%nat).
Proof. induction m as [|m IH]; intros H; [constructor|]. econstructor; [apply IH; intros; apply H; lia | apply (H m); lia]. Qed.

(** ** One more full level, from any tape *)
Theorem one_more_level ls : start ls -> exists l q, start (ls ++ [l]) /\ forall p g t, run q p -> 11 <= g -> p 0%nat = tape_of ls (ones ls) g t ->
  exists i g' t', (i <= q)%nat /\ 11 <= g' /\ p i = tape_of (ls ++ [l]) (ones (ls ++ [l])) g' t'.
Proof.
  intros Hl. destruct (next_exists ls Hl) as (N & T0 & w0 & Hn). pose proof Hn as (K & He & HN & _ & Hs & _).
  destruct (level_exists N (Z.of_nat (length ls) + 4) T0 w0 ltac:(lia) HN He) as (h & T1 & w1 & _ & Hl2).
  specialize (Hl2 [] (lv_nil _ _ _)).
  assert (Hfull : full N (S h)) by (inversion Hl2; assumption).
  assert (Hfit := full_fits N (Z.of_nat (length ls) + 4) _ ltac:(lia) HN Hfull).
  exists (Lev N (S h) T0 w0 (T1 - 3 * (2 * N + 3) - 14)), ((4 + (2 * S (S h) + 3)) * 2 ^ S (length ls))%nat.
  split; [apply Hs, Hl2|]. intros p g t Hp Hg H0.
  destruct (visits_ones ls N T0 w0 _ p (G g :: t) _ Hl Hn Hp Hg H0 (le_n _)) as (b & Hb0 & Hb & Hv).
  destruct (level_starts N T0 w0 b He ltac:(intros j Hj; apply Hv; lia)) as (s & R0 & Hs1 & E0 & HR0).
  pose proof (visits_of N T0 w0 b s (2 * S (S h) + 0) ltac:(intros j Hj; apply Hv; lia)) as H1.
  pose proof (visits_of N T0 w0 b (2 * S (S h) + 0 + s) 4 ltac:(intros j Hj; apply Hv; lia)) as H2.
  destruct (visits_marks N T0 w0 (b s) He 0) with (m := S (S h)) (b := b (2 * S (S h) + 0 + s)%nat) as (R & E1 & HR);
    [intros b0 Hb1; inversion Hb1; subst; eauto | intros j Hj; apply Hfit; lia | exact H1|].
  destruct (visits_clean N T0 w0 h _ He Hfull (Hfit (S h) ltac:(lia)) R E1 HR _ H2) as (g' & t' & Hg' & E2).
  exists ((4 + (2 * S (S h) + 0 + s)) * 2 ^ S (length ls))%nat, g', t'. split; [apply Nat.mul_le_mono_r; lia|]. split; [exact Hg'|].
  destruct (Hb (4 + (2 * S (S h) + 0 + s))%nat ltac:(lia)) as [-> _]. rewrite E2.
  unfold ones. rewrite app_length. cbn [length]. rewrite Nat.add_1_r.
  replace (repeat true (S (S (length ls)))) with (true :: repeat true (length ls) ++ [true]) by (rewrite <- repeat_cons; reflexivity).
  cbn [repeat app tape_of put odR]. unfold near. rewrite tape_snoc by apply repeat_length.
  unfold group, lead, odd_group. cbn [lN lw lh]. rewrite <- !app_assoc. reflexivity.
Qed.

(** ** The number of full levels grows without end: K more levels within q restarts, whatever stands behind the first ones,
    unless a walker meets a failed condition before that (then there are no q restarts).  [levels_grow_run] speaks about
    any run of restarts: the tape with K more levels is one of the tapes of this very run. *)
Theorem levels_grow_run K : forall ls, start ls -> exists ls' q, start ls' /\ length ls' = (length ls + K)%nat /\ forall p g t, run q p -> 11 <= g ->
  p 0%nat = tape_of ls (ones ls) g t -> exists i g' t', (i <= q)%nat /\ 11 <= g' /\ p i = tape_of ls' (ones ls') g' t'.
Proof.
  induction K as [|K IH]; intros ls Hl.
  - exists ls, O. split; [exact Hl|]. split; [lia|]. intros p g t _ Hg H0. exists O, g, t. auto.
  - destruct (one_more_level ls Hl) as (l & q1 & Hl1 & H1). destruct (IH _ Hl1) as (ls' & q2 & Hl' & Hlen & H2).
    exists ls', (q1 + q2)%nat. split; [exact Hl'|]. split; [rewrite Hlen, app_length; cbn [length]; lia|].
    intros p g t Hp Hg H0. destruct (H1 p g t ltac:(intros i Hi; apply Hp; lia) Hg H0) as (i & g1 & t1 & Hi & Hg1 & E1).
    destruct (H2 (fun j => p (j + i)%nat) g1 t1 ltac:(intros j Hj; apply (Hp (j + i)%nat); lia) Hg1 E1) as (j & g' & t' & Hj & Hg' & E2).
    exists (j + i)%nat, g', t'. split; [lia|]. auto.
Qed.
Theorem levels_grow K : forall ls, start ls -> exists ls' q, start ls' /\ length ls' = (length ls + K)%nat /\ forall g t y, 11 <= g ->
  cyclesA q (tape_of ls (ones ls) g t) y ->
  exists i g' t', (i <= q)%nat /\ 11 <= g' /\ cyclesA i (tape_of ls (ones ls) g t) (tape_of ls' (ones ls') g' t').
Proof.
  intros ls Hl. destruct (levels_grow_run K ls Hl) as (ls' & q & Hl' & Hlen & H). exists ls', q. split; [exact Hl'|]. split; [exact Hlen|].
  intros g t y Hg Hy. apply run_of in Hy as (p & Hp & H0 & _). destruct (H p g t Hp Hg H0) as (i & g' & t' & Hi & Hg' & E).
  exists i, g', t'. split; [exact Hi|]. split; [exact Hg'|]. rewrite <- H0, <- E. exact (run_part q p Hp i 0%nat Hi).
Qed.
End Grow.
Print Assumptions levels_grow_run.
Print Assumptions levels_grow.
