(** * The levels come out of any tape

    Machine [1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA], round model of NearEnd.v.

    [level_emerges]: behind any number k of full levels stands any tape whatever.  As long as the walkers get through (no
    side condition of the round model fails), the next level fills up by itself: after s + 2m visits, 2^(k+1) restarts
    each, it has m exact odd marks, up to all marks of a full level.  s = 1 or 2.
    Why: a walker that overflows in a gap leaves an exact first block there ([first_block]), and every gap behind that
    block is at least 2*4^n - 2.  That is always long enough for the next walker to overflow behind the exact marks, so
    each pair of visits ([visit_even], [visit_odd]) adds one exact mark.
    Absorptions by the old main counter are included (class [Absorb]): all that is asked of one is that it leaves the walker's
    blocks and then a long gap; absorb_check.py checks this on the simulated ones.
    Not covered: whether a walker fails further out, and what stands behind the marks when the level has all of them.

    coqc -Q . BusyCoq NearEnd.v, then Fill.v, then Emerge.v (Coq 8.20.1, 30 s); emerge_check.py tests random tapes. *)
From Coq Require Import ZArith Lia List Bool.
From BusyCoq Require Import NearEnd Fill.
Import ListNotations.
Open Scope Z_scope.

Ltac fields := cbn [NearEnd.ks NearEnd.T NearEnd.v NearEnd.n NearEnd.z NearEnd.tl] in *.

(** ** The round model is deterministic *)
Definition dead (s : cfg) := 0 <= M (n s) - v s /\ 2 * (M (n s) - v s) + Z2 (n s) + 9 <= z s /\ 1 <= n s.
Lemma dead_end s s' : dead s -> step s s' -> False.
Proof.
  intros (H1 & H2 & H3) H. pose proof (Z2_eq (n s) ltac:(lia)). pose proof (p4pos (n s + 1) ltac:(lia)).
  destruct H; fields; try lia.
Qed.
Lemma step_det a b c : step a b -> step a c -> b = c \/ b = a \/ c = a.
Proof.
  intros H1 H2. destruct H1; inversion H2; subst; try lia.
  all: first [ left; reflexivity | left; f_equal; lia | right; left; f_equal; lia | right; right; f_equal; lia
             | exfalso; Z.div_mod_to_equations; lia 
             | left; match goal with H : 2 * (?x + ?a) = 2 * (?x + ?b) |- _ => replace b with a by lia end; reflexivity
             | left; match goal with H : 2 * (?x + ?a) = 2 * (?x + ?b) |- _ => replace a with b by lia end; reflexivity ].
Qed.

(** ** Absorptions
    In the real run the remains of the old main counter stand behind the listed gaps: [tl = []] means that the mark behind
    the present gap is the first mark of the remains.  A walker that gets there is absorbed, and what is left of its restart
    is its blocks, one long gap g and new remains.  How g comes about is not modelled; [merge T v n z g] is any relation
    that leaves a long gap.  The pure run has no absorptions ([pure]). *)
Class Absorb := { merge : Z -> Z -> Z -> Z -> Z -> Prop;
  merge_big : forall T v n z g, merge T v n z g -> T + 8 * (M n - v) + 2 * 4 ^ (n + 2) <= g }.
#[export] Instance pure : Absorb | 100 := { merge := fun _ _ _ _ _ => False; merge_big := fun _ _ _ _ _ H => False_ind _ H }.
Definition arrived (s : cfg) := tl s = [] /\ (z s = 0 \/ z s = 1) /\ v s <= M (n s).
Lemma arrived_end s s' : arrived s -> step s s' -> s' = s.
Proof.
  intros (H1 & H2 & H3) H. destruct H; fields; try discriminate; subst; try (exfalso; Z.div_mod_to_equations; lia).
  assert (I = 0) by lia. subst I. f_equal; lia.
Qed.

Section Emerge.
Context {A : Absorb}.

(** ** What a walker leaves, from any state on *)
Inductive leavesC (s : cfg) : list tok -> Prop :=
| lvC k T v n z t' c i : steps s (Cfg k T v n z t') -> c = M n - v -> 0 <= c -> 2 * c + Z2 n + 9 <= z -> n = Z.of_nat i + 1 ->
    1 <= n -> leavesC s (gaps (k ++ [T + 2 * c - (4 * n - 1)]) ++ stairs i ++ E :: G (z - (2 * c + Z2 n + 9)) :: t')
| lvA k T v n z g : steps s (Cfg k T v n z []) -> z = 0 \/ z = 1 -> v <= M n -> merge T v n z g -> leavesC s (gaps (k ++ [g])).
Lemma end_steps d a b : (forall x, step d x -> x = d) -> steps a d -> step a b -> steps b d.
Proof.
  intros He H. revert b. induction H as [d | a a1 d Ha Hr IH]; intros b Hs; [rewrite (He _ Hs); constructor|].
  destruct (step_det _ _ _ Hs Ha) as [-> | [-> | ->]].
  - exact Hr.
  - exact (st_step _ _ _ Ha Hr).
  - apply IH; auto.
Qed.
Lemma leaves_step a b out : step a b -> leavesC a out -> leavesC b out.
Proof.
  intros Hs [k T v n z t' c i H Hc Hc0 Hz Hn Hn1 | k T v n z g H Hz Hv Hm].
  - enough (steps b (Cfg k T v n z t')) by (eapply lvC; eassumption).
    apply (end_steps _ a); auto. intros x Hx. exfalso. eapply dead_end; [|exact Hx]. unfold dead; fields; lia.
  - enough (steps b (Cfg k T v n z [])) by (eapply lvA; eassumption).
    apply (end_steps _ a); auto. intros x Hx. apply arrived_end; [|exact Hx]. unfold arrived. auto.
Qed.
Lemma leaves_steps a b out : steps a b -> leavesC a out -> leavesC b out.
Proof. induction 1 as [|a b c H _ IH]; auto. intros Ho. apply IH, (leaves_step _ _ _ H Ho). Qed.

(** blocks already laid come first, and the rest does not depend on them *)
Lemma unframe_step k0 k T v n z t s' : step (Cfg (k0 ++ k) T v n z t) s' ->
  exists k', ks s' = k0 ++ k' /\ step (Cfg k T v n z t) (Cfg k' (NearEnd.T s') (NearEnd.v s') (NearEnd.n s') (NearEnd.z s') (NearEnd.tl s')).
Proof.
  intros H. inversion H; subst; fields; rewrite <- ?app_assoc; eexists; (split; [reflexivity|]);
    [apply s_inc | apply s_even | apply s_evenE | apply s_odd | apply s_over | eapply s_overe]; eauto.
Qed.
Lemma unframe k0 s d : steps s d -> forall k, ks s = k0 ++ k ->
  exists k', ks d = k0 ++ k' /\ steps (Cfg k (T s) (v s) (n s) (z s) (tl s)) (Cfg k' (T d) (v d) (n d) (z d) (tl d)).
Proof.
  induction 1 as [s | s a d H _ IH]; intros k E; [exists k; split; [exact E | constructor]|].
  destruct s as [ks0 T0 v0 n0 z0 t0]. fields. subst ks0. destruct (unframe_step _ _ _ _ _ _ _ _ H) as (k1 & E1 & H1).
  destruct (IH k1 E1) as (k' & E' & H'). exists k'. split; [exact E'|]. eapply st_step; eassumption.
Qed.
Lemma leaves_unframe k0 k T v n z t out : leavesC (Cfg (k0 ++ k) T v n z t) out ->
  exists out', out = gaps k0 ++ out' /\ leavesC (Cfg k T v n z t) out'.
Proof.
  intros [k1 T1 v1 n1 z1 t1 c i H Hc Hc0 Hz Hn Hn1 | k1 T1 v1 n1 z1 g H Hz Hv Hm];
    destruct (unframe k0 _ _ H k eq_refl) as (k' & E & H'); fields; subst k1.
  - eexists. split; [|eapply lvC; eassumption]. rewrite <- app_assoc, gaps_app, <- app_assoc. reflexivity.
  - eexists. split; [|eapply lvA; eassumption]. rewrite <- app_assoc, gaps_app. reflexivity.
Qed.
Lemma leaves_reach s out : 0 <= n s -> ks s = [] -> leavesC s out -> exists g t, out = G g :: t /\ reach s <= g.
Proof.
  intros HN Hk Ho. destruct s as [ks0 T0 v0 n0 z0 t0]. fields. subst ks0.
  assert (HR : forall d, steps (Cfg [] T0 v0 n0 z0 t0) d -> roomy (reach (Cfg [] T0 v0 n0 z0 t0)) d /\ 0 <= n d).
  { intros d Hs. apply (roomy_steps _ _ _ Hs HN). unfold roomy; fields; lia. }
  destruct Ho as [k T v n z t' c i Hs Hc Hc0 _ _ _ | k T v n z g Hs Hz Hv Hm]; destruct (HR _ Hs) as [H1 H2];
    unfold roomy in H1; fields; unfold reach in H1 at 2; fields;
    (destruct k as [|b k]; cbn [app gaps map]; do 2 eexists; (split; [reflexivity|]); [|lia]); [lia|].
  apply merge_big in Hm. pose proof (p4pos (n + 2)). lia.
Qed.
(* without a block so far a walker has only gained digits *)
Lemma no_block s d : steps s d -> 0 <= n s -> ks d = [] -> ks s = [] /\ n s <= n d /\ reach s <= reach d.
Proof.
  induction 1 as [s | s a d Ha _ IH]; intros HN Hk; [repeat split; auto; lia|].
  assert (Hr := roomy_step (reach s) _ _ Ha HN). unfold roomy in Hr.
  assert (Hn : 0 <= n a) by (destruct Ha; fields; lia).
  destruct (IH Hn Hk) as (H1 & H2 & H3). rewrite H1 in Hr.
  assert (Hs : ks s = [] /\ n s <= n a) by (destruct Ha; fields; try (split; [exact H1 | lia]); destruct k; discriminate).
  destruct Hs as [Hs1 Hs2]. rewrite Hs1 in Hr. destruct (Hr ltac:(lia)) as [Hr1 _]. repeat split; [exact Hs1 | lia | lia].
Qed.

(** ** The first block, when the gap is long enough: it is exact, and the gap behind it is long *)
Definition wide (B : Z) (l : list tok) := match l with G g :: _ => B <= g | _ => False end.
Lemma stairs_wide i r : wide (2 * 4 ^ (Z.of_nat i + 2) - 2) (stairs (S i) ++ r).
Proof. cbn. lia. Qed.
Lemma dead_out T w n z t out : 0 <= w -> 2 <= n -> 2 * w + Z2 n + 9 <= z -> leavesC (At [] T w n z t) out ->
  out = G (T + 2 * w - 4 * n + 1) :: stairs (Z.to_nat n - 1) ++ E :: G (z - (2 * w + Z2 n + 9)) :: t.
Proof.
  intros Hw Hn Hz Ho. assert (Hd : dead (At [] T w n z t)) by (unfold dead, At; fields; lia).
  pose proof (Z2_eq n). pose proof (p4pos (n + 1)).
  destruct Ho as [k1 T1 v1 n1 z1 t1 c i Hs Hc Hc0 Hz1 Hi Hn1 | k1 T1 v1 n1 z1 g Hs Hz1 _ _];
    remember (At [] T w n z t) as a eqn:Ea;
    (match type of Hs with steps _ ?d => remember d as b eqn:Eb end; destruct Hs as [a | a a1 b Ha _]; [|destruct (dead_end _ _ Hd Ha)]);
    rewrite Ea in Eb; unfold At in Eb; injection Eb as <- <- <- <- <- E1; [subst t1 | lia].
  cbn [app gaps map]. replace (Z.to_nat n - 1)%nat with i by lia. replace c with w by lia. f_equal. f_equal. lia.
Qed.
Lemma first_block T w n z t out : 2 <= n -> 0 <= w -> 2 * w + 4 * n + 10 <= z -> leavesC (At [] T w n z t) out ->
  exists out', out = G (T + 2 * w - 4 * n + 1) :: out' /\ wide (2 * 4 ^ n - 2) out'.
Proof.
  intros Hn Hw Hz Ho.
  destruct (Z_lt_le_dec z (2 * w + Z2 n + 9)) as [Hd|Hd].
  - assert (Hdiv := Z.div_mod z 2 ltac:(lia)). assert (Hm2 := Z.mod_pos_bound z 2 ltac:(lia)).
    pose proof (p4mod n ltac:(lia)) as [q Hq]. pose proof (p4lin n). set (J := Z.min (z / 2 - w) (4 ^ n)) in *.
    assert (Hs : step (At [] T w n z t) (Cfg ([] ++ [T + 2 * (M n - (M n - w)) - (4 * n - 1)]) (4 * n - 7 + 2 * J)
                   ((3 * J - 5 - 4 ^ n) / 3) (n - 1) (z - 2 * (M n - (M n - w) + J)) t)).
    { assert (H16 : 4 ^ n = 16 * 4 ^ (n - 2)) by (replace n with (2 + (n - 2)) at 1 by lia; rewrite Z.pow_add_r by lia; reflexivity).
      pose proof (p4lin (n - 2)). unfold At. apply (s_over _ _ _ _ _ _ _ J); unfold J; try lia.
      - Z.div_mod_to_equations; lia.
      - unfold low. pose proof (M_eq (n - 1)) as HM. replace (n - 1 + 1) with n in * by lia. Z.div_mod_to_equations; lia. }
    apply (leaves_step _ _ _ Hs) in Ho. cbn [app] in Ho. rewrite <- (app_nil_r [_]) in Ho.
    apply leaves_unframe in Ho as (out' & -> & Ho). exists out'. split; [cbn [gaps map app]; f_equal; f_equal; lia|].
    apply leaves_reach in Ho as (g & t0 & -> & Hg); [|fields; lia | reflexivity]. unfold reach in Hg. fields. cbn [wide].
    pose proof (M_eq (n - 1)) as HM. replace (n - 1 + 1) with n in HM by lia.
    clear -Hg HM Hq Hn. Z.div_mod_to_equations; lia.
  - rewrite (dead_out T w n z t out) by (auto; lia). eexists. split; [reflexivity|].
    replace (Z.to_nat n - 1)%nat with (S (Z.to_nat (n - 2))) by lia.
    pose proof (stairs_wide (Z.to_nat (n - 2)) (E :: G (z - (2 * w + Z2 n + 9)) :: t)) as HW.
    replace (Z.of_nat (Z.to_nat (n - 2)) + 2) with n in HW by lia. exact HW.
Qed.

(** ** One walker at a level with m exact marks and anything behind them *)
Definition B N := 2 * 4 ^ N - 2.
Lemma even_core N m k T0 w0 g t : entry N w0 -> fits N m -> B (N + 1) <= g ->
  exists T w z0, steps (At k T0 w0 N (2 * w0 + 2 * N + 28) (even_group N m ++ G g :: t))
      (At (k ++ (T0 + 2 * w0 - 4 * N + 1) :: gz (-1) N (4 * (N + 10)) m) T w N z0 t) /\ 0 <= w /\ 2 * w + 4 * N + 10 <= z0 /\
  T + 2 * w - 4 * N + 1 = 2 * 4 ^ (N + 1) + (6 * N - 10 + -1 * (9 * (16 ^ Z.of_nat m * (4 * (N + 10))))) / 5.
Proof.
  intros He Hf Hg. pose proof He as (HN & [q Hq] & Hw0 & Hlow). unfold fits, B in *.
  pose proof (M_eq N) as HM. pose proof (p4s N) as HP. pose proof (p4big N HN) as Hbig. pose proof (Z2_eq N) as HZ.
  destruct m as [|c].
  - change (16 ^ Z.of_nat 0) with 1 in *. rewrite (div5 _ (- 6 * N - 74)) by lia.
    exists (10 * N + 23), (4 ^ (N + 1) - 6 * N - 49), (g - 4 * N + 4). split; [|lia].
    unfold even_group. cbn [gz gaps map app].
    assert (Hd : (2 * w0 + 2 * N + 28) / 2 = w0 + N + 14)
      by (replace (2 * w0 + 2 * N + 28) with ((w0 + N + 14) * 2) by lia; apply Z.div_mul; lia).
    eapply step_conv.
    { unfold At. apply (s_overe _ _ _ _ _ _ _ w0 (N + 14) (2 * N - 2) (3 * (M N - (4 ^ (N + 1) - 6 * N - 49)))); try lia.
      - rewrite Z.mul_comm. apply Z_mod_mult.
      - rewrite Z.mul_comm, Z.div_mul by lia. lia.
      - rewrite Z.mul_comm, Z.div_mul by lia. unfold low. lia. }
    rewrite (Z.mul_comm 3), Z.div_mul by lia. cfg_eq.
  - assert (Hc : 6 * (16 ^ Z.of_nat (S c) * (N + 10)) <= 5 * 4 ^ N) by lia.
    destruct (die_level N c k T0 w0 g t He Hc) as (T & w & r & Hs & Hr & -> & ->).
    rewrite (div5 _ (- 36 * r - 6 * N - 2)) by lia.
    assert (1 * (N + 10) <= 16 ^ Z.of_nat (S c) * (N + 10)) by (apply Z.mul_le_mono_nonneg_r; [|pose proof (p16pos (S c))]; lia).
    do 3 eexists. split; [exact Hs|]. lia.
Qed.
Lemma odd_core N m k T0 w0 x t : entry N w0 -> fits N m -> B N <= x ->
  exists k' T w z0, steps (At k T0 w0 N (2 * w0 - N + 4) (gaps (gz (-1) N (4 * (N + 10)) m) ++ G x :: t))
      (At (k ++ k') T w (N + 1) z0 t) /\ 0 <= w /\ 2 * w + 4 * (N + 1) + 10 <= z0 /\
  k' ++ [T + 2 * w - 4 * (N + 1) + 1] = (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) m.
Proof.
  intros He Hf Hx. pose proof He as (HN & [q Hq] & Hw0 & Hlow). unfold fits, B in *.
  pose proof (M_eq N) as HM. pose proof (p4s N) as HP. pose proof (p4big N HN) as Hbig.
  destruct (gz_head (-1) N (4 * (N + 10)) m x t) as (z1 & t1 & Ht1). rewrite <- Ht1.
  assert (Hz1 : z1 = match m with O => x | S _ => 2 * 4 ^ (N + 1) - 6 * N - 74 end).
  { destruct m; cbn [gz gaps map app] in Ht1; apply Ginj in Ht1 as [-> _]; [reflexivity|]. rewrite (div5 _ (- 6 * N - 74)) by lia. lia. }
  assert (Lead2 : steps (At k T0 w0 N (2 * w0 - N + 4) (G z1 :: t1)) (At k (T0 + 2 * w0 + 3 * N + 28) 0 (N + 1) (z1 - 4 * N - 18) t1)).
  { eapply st_step. { unfold At. apply (s_inc _ _ _ _ _ _ (w0 - q + 1)); unfold low; lia. }
    eapply steps_eq; [|eapply steps_conv; [apply (mark_odd k (T0 + 2 * w0 - N + 3) (q - 1) N z1 t1); destruct m; lia | cfg_eq]].
    unfold At. cfg_eq. }
  destruct m as [|h].
  - cbn [gz gaps map app] in Ht1. apply Ginj in Ht1 as [_ ->].
    exists [], (T0 + 2 * w0 + 3 * N + 28), 0, (z1 - 4 * N - 18). rewrite app_nil_r. split; [exact Lead2|].
    split; [lia|]. split; [lia|]. cbn [app gz]. f_equal. lia.
  - destruct (gz_head (-1) N (16 * (4 * (N + 10))) h x t) as (z2 & t2 & Ht2).
    assert (Et : t1 = G z2 :: t2).
    { rewrite Ht2. cbn [gz gaps map app] in Ht1. apply Ginj in Ht1 as [_ ->]. reflexivity. }
    rewrite p16s in Hf. pose proof (p16pos h).
    assert (1 * (N + 10) <= 16 ^ Z.of_nat h * (N + 10)) by (apply Z.mul_le_mono_nonneg_r; lia).
    destruct (odd_run N x t HN h (k ++ [T0 + 2 * w0 - N + 25]) (N + 8) z2 t2)
      as (r & Hr & Hs); [rewrite Ht2; do 4 f_equal; lia | lia | |].
    { replace (5 * (N + 8) - N) with (4 * (N + 10)) by lia. lia. }
    replace (5 * (N + 8) - N) with (4 * (N + 10)) in * by lia.
    exists ((T0 + 2 * w0 - N + 25) :: gz 1 N (4 * (4 * (N + 10))) h), (2 * 4 ^ (N + 1) + 6 * N + 7 - 12 * r), (24 * r - 4 * N - 3), x.
    split; [|split; [lia|split; [lia|]]].
    2:{ rewrite gz_snoc. cbn [app]. replace (16 * (N + 10)) with (4 * (4 * (N + 10))) by lia.
        rewrite (div5 _ (36 * r - 6 * N - 2)) by lia. apply (f_equal (cons _)). apply (f_equal (app _)). f_equal. lia. }
    eapply steps_trans; [exact Lead2|]. eapply steps_trans.
    { rewrite Et. replace (z1 - 4 * N - 18) with (2 * (4 ^ (N + 1) - 5 * N - 46)) by lia.
      apply (mark_over _ _ _ _ _ _ _ (4 ^ (N + 1) - 5 * N - 46)); lia. }
    eapply steps_eq; [|eapply steps_conv; [exact Hs|]].
    + cfg_eq.
    + rewrite <- app_assoc. reflexivity.
Qed.

(** What one restart makes of the tape behind the full levels ls (all bits even before the visit's 2^(k+1) restarts and
    after them): see [visit_cycles].  d = T0 - 3N - 14 is what the lead gap loses while the lower levels turn odd again. *)
Definition visit N T0 w0 (a b : list tok) := exists g t g1 t1, a = G g :: t /\ b = G (g1 - (T0 - 3 * N - 14)) :: t1 /\ 11 <= g /\
  leavesC (At [] T0 w0 N (g - 11) t) (G g1 :: t1).
Definition evR N w0 m R := G (2 * w0 + 2 * N + 39) :: gaps (gz 1 N (16 * (N + 10)) m) ++ R.
Definition odR N w0 m R := G (2 * w0 - N + 15) :: gaps (gz (-1) N (4 * (N + 10)) m) ++ R.

Lemma visit_even N T0 w0 m R b : entry N w0 -> fits N m -> wide (B (N + 1)) R -> visit N T0 w0 (evR N w0 m R) b ->
  exists R', b = odR N w0 (S m) R' /\ wide (B N) R'.
Proof.
  intros He Hf HR (g & t & g1 & t1 & Ea & -> & _ & Ho). destruct R as [|[x|] R]; [destruct HR | | destruct HR]. pose proof He as (HN & _).
  unfold evR in Ea. apply Ginj in Ea as [<- <-]. cbn [wide] in HR.
  destruct (even_core N m [] T0 w0 x R He Hf HR) as (T & w & z0 & Hs & Hw & Hz & HT). unfold even_group in Hs.
  replace (2 * w0 + 2 * N + 39 - 11) with (2 * w0 + 2 * N + 28) in Ho by lia.
  apply (leaves_steps _ _ _ Hs) in Ho. unfold At in Ho. rewrite app_nil_l, <- (app_nil_r (_ :: _)) in Ho.
  apply leaves_unframe in Ho as (o1 & E1 & Ho). apply first_block in Ho as (o2 & -> & HW); [|lia|lia|lia].
  exists o2. split; [|exact HW]. cbn [gaps map app] in E1. apply Ginj in E1 as [-> ->]. unfold odR. rewrite gz_snoc, gaps_app, <- app_assoc, <- HT.
  cbn [gaps map app]. f_equal. f_equal. lia.
Qed.
Lemma visit_odd N T0 w0 m R b : entry N w0 -> fits N m -> wide (B N) R -> visit N T0 w0 (odR N w0 m R) b ->
  exists R', b = evR N w0 m R' /\ wide (B (N + 1)) R'.
Proof.
  intros He Hf HR (g & t & g1 & t1 & Ea & -> & _ & Ho). destruct R as [|[x|] R]; [destruct HR | | destruct HR]. pose proof He as (HN & _).
  unfold odR in Ea. apply Ginj in Ea as [<- <-]. cbn [wide] in HR.
  destruct (odd_core N m [] T0 w0 x R He Hf HR) as (k' & T & w & z0 & Hs & Hw & Hz & HK).
  replace (2 * w0 - N + 15 - 11) with (2 * w0 - N + 4) in Ho by lia.
  apply (leaves_steps _ _ _ Hs) in Ho. unfold At in Ho. rewrite app_nil_l, <- (app_nil_r k') in Ho.
  apply leaves_unframe in Ho as (o1 & E1 & Ho). apply first_block in Ho as (o2 & -> & HW); [|lia|lia|lia].
  exists o2. split; [|exact HW]. apply (f_equal gaps) in HK. rewrite gaps_app in HK.
  apply (f_equal (fun l => l ++ o2)) in HK. rewrite <- app_assoc in HK. unfold gaps in HK, E1. cbn [map app] in HK, E1. rewrite <- E1 in HK. apply Ginj in HK as [-> ->]. unfold evR. f_equal. f_equal. lia.
Qed.

(** ** The first visit: a long gap gives the lead gap of the level at once, a short one gives a long one *)
Lemma visit_long N T0 w0 g t b : entry N w0 -> 2 * w0 + 4 * N + 21 <= g -> visit N T0 w0 (G g :: t) b ->
  exists R', b = odR N w0 0 R' /\ wide (B N) R'.
Proof.
  intros (HN & _ & Hw0 & _) Hg (g' & t' & g1 & t1 & Ea & -> & _ & Ho). apply Ginj in Ea as [<- <-].
  apply first_block in Ho as (o2 & E1 & HW); [|lia|lia|lia]. apply Ginj in E1 as [-> ->].
  exists o2. split; [|exact HW]. unfold odR. cbn [gz gaps map app]. f_equal. f_equal. lia.
Qed.
(* a walker that meets a mark while it still lacks e: its first block is longer by 6e + 12 *)
Definition late e R0 (s : cfg) := (ks s = [] /\ reach s = R0 /\ 0 <= z s /\ e <= M (n s) - v s - z s / 2) \/ roomy (R0 + 6 * e + 12) s.
Lemma late_step e R0 s s' : 0 <= e -> step s s' -> 0 <= n s -> late e R0 s -> late e R0 s'.
Proof.
  intros He H Hn [(Hk & HR & Hz & Hl) | HR]; [|right; exact (proj1 (roomy_step _ _ _ H Hn HR))].
  destruct H; unfold late, roomy, reach in *; fields; subst k; cbn [app] in *.
  - left. split; [reflexivity|]. split; [lia|]. Z.div_mod_to_equations; lia.
  - right. change (0 / 2) with 0 in Hl. rewrite M_s by lia. lia.
  - right. change (0 / 2) with 0 in Hl. rewrite M_4 by lia. lia.
  - right. change (1 / 2) with 0 in Hl. rewrite M_s in * by lia. lia.
  - lia.
  - lia.
Qed.
Lemma late_steps e R0 s s' : 0 <= e -> steps s s' -> 0 <= n s -> late e R0 s -> late e R0 s'.
Proof.
  intros He. induction 1 as [|a b d H _ IH]; auto. intros Hn HL. apply IH; [|apply (late_step _ _ a); auto].
  destruct H; fields; lia.
Qed.
Lemma late_block e T w n z t out : 0 <= e -> 2 <= n -> 0 <= z -> z / 2 + e <= w -> leavesC (At [] T w n z t) out ->
  wide (T + 2 * w - 4 * n + 1 + 6 * e + 12) out.
Proof.
  intros He Hn Hz0 Hz Ho.
  assert (HL : forall d, steps (At [] T w n z t) d -> late e (T + 2 * w - 4 * n + 1) d).
  { intros d Hs. apply (late_steps e _ _ _ He Hs); [unfold At; fields; lia|]. unfold At, late, reach. fields. left.
    split; [reflexivity|]. split; [lia|]. lia. }
  destruct Ho as [k T1 v n1 z1 t0 c i Hs Hc Hc0 Hz1 _ Hn1 | k T1 v n1 z1 g Hs Hz1 Hv Hm]; destruct (HL _ Hs) as [(H0 & H1 & H2 & Hl) | HR]; fields.
  - exfalso; pose proof (Z2_eq n1); pose proof (p4pos (n1 + 1)); Z.div_mod_to_equations; lia.
  - unfold roomy, reach in HR. fields. destruct k as [|b k]; cbn [app gaps map wide]; lia.
  - subst k. cbn [app gaps map wide]. unfold reach in H1. fields. apply merge_big in Hm.
    destruct (no_block _ _ Hs) as (_ & H3 & _); [unfold At; fields; lia | reflexivity|]. unfold At in H3. fields.
    pose proof (p4lin (n1 + 2)). Z.div_mod_to_equations; lia.
  - unfold roomy, reach in HR. fields. destruct k as [|b k]; cbn [app gaps map wide]; [|lia]. apply merge_big in Hm.
    destruct (no_block _ _ Hs) as (_ & H3 & _); [unfold At; fields; lia | reflexivity|]. unfold At in H3. fields.
    pose proof (p4lin (n1 + 2)). lia.
Qed.
Lemma visit_short N T0 w0 g t b : entry N w0 -> g <= 2 * w0 - 2 * N -> visit N T0 w0 (G g :: t) b ->
  exists g1 t1, b = G g1 :: t1 /\ 2 * w0 + 4 * N + 21 <= g1.
Proof.
  intros (HN & _ & Hw0 & _) Hg (g' & t' & g1 & t1 & Ea & -> & Hg' & Ho). apply Ginj in Ea as [<- <-].
  do 2 eexists. split; [reflexivity|]. apply (late_block (N + 5)) in Ho; [|lia|lia|lia|Z.div_mod_to_equations; lia].
  cbn [wide] in Ho. lia.
Qed.

Inductive visits N T0 w0 : nat -> list tok -> list tok -> Prop :=
| vs_0 a : visits N T0 w0 0 a a
| vs_S m a b c : visits N T0 w0 m a b -> visit N T0 w0 b c -> visits N T0 w0 (S m) a c.
Lemma visits_marks N T0 w0 a : entry N w0 -> forall s, (forall b, visits N T0 w0 s a b -> exists R, b = odR N w0 0 R /\ wide (B N) R) ->
  forall m b, (forall j, (j < m)%nat -> fits N j) -> visits N T0 w0 (2 * m + s) a b -> exists R, b = odR N w0 m R /\ wide (B N) R.
Proof.
  intros He s Hs m. induction m as [|m IH]; intros b Hf H; [apply Hs, H|].
  replace (2 * S m + s)%nat with (S (S (2 * m + s))) in H by lia. inversion H as [|? ? b2 ? H2 V2]; subst. inversion H2 as [|? ? b1 ? H1 V1]; subst.
  destruct (IH b1) as (R & -> & HR); [intros; apply Hf; lia | exact H1|].
  destruct (visit_odd N T0 w0 m R b2 He (Hf m ltac:(lia)) HR V1) as (R2 & -> & HR2).
  exact (visit_even N T0 w0 m R2 b He (Hf m ltac:(lia)) HR2 V2).
Qed.

Lemma first_visits N T0 w0 g t s : entry N w0 -> (s = 1%nat /\ 2 * w0 + 4 * N + 21 <= g) \/ (s = 2%nat /\ g <= 2 * w0 - 2 * N) ->
  forall c, visits N T0 w0 s (G g :: t) c -> exists R, c = odR N w0 0 R /\ wide (B N) R.
Proof.
  intros He Hs1 c Hc. destruct Hs1 as [[-> Hg1] | [-> Hg1]].
  - inversion Hc as [|? ? c1 ? H1 V1]; subst. inversion H1; subst. exact (visit_long _ _ _ _ _ _ He Hg1 V1).
  - inversion Hc as [|? ? c1 ? H1 V1]; subst. inversion H1 as [|? ? c2 ? H2 V2]; subst. inversion H2; subst.
    destruct (visit_short _ _ _ _ _ _ He Hg1 V2) as (g1 & t1 & -> & Hg2). exact (visit_long _ _ _ _ _ _ He Hg2 V1).
Qed.

(** ** Restarts *)
(* one restart: the walker dies, or it is absorbed by the remains behind the listed gaps *)
Inductive cycleA : list tok -> list tok -> Prop :=
| cy_die a y : cycle a y -> cycleA a y
| cy_abs g t k T v n z g1 : 32 <= g -> steps (Cfg [] 74 2116 5 (g - 32) t) (Cfg k T v n z []) -> z = 0 \/ z = 1 -> v <= M n ->
    merge T v n z g1 -> 46 <= hd 0 (k ++ [g1]) -> cycleA (G g :: t) (cut (gaps (k ++ [g1]))).
Inductive cyclesA : nat -> list tok -> list tok -> Prop :=
| csA_0 a : cyclesA 0 a a
| csA_S m a b c : cycleA a b -> cyclesA m b c -> cyclesA (S m) a c.
Lemma cycles_A m a y : cycles m a y -> cyclesA m a y.
Proof. induction 1; econstructor; eauto using cycleA. Qed.
Lemma cycle_leaves a y : cycleA a y -> exists g t out, a = G g :: t /\ leavesC (Cfg [] 74 2116 5 (g - 32) t) out /\ y = cut out.
Proof.
  intros [a0 y0 [g t k T v n z t' c i _ Hs Hc Hc0 Hz Hn Hn1 _] | g t k T v n z g1 _ Hs Hz Hv Hm _]; do 3 eexists;
    (split; [reflexivity|]); (split; [|reflexivity]); [eapply lvC | eapply lvA]; eassumption.
Qed.
Lemma steps_end a d d' : steps a d -> steps a d' -> dead d -> (forall x, step d' x -> x = d') -> d = d'.
Proof.
  intros H H' Hd He. assert (H1 : steps d d').
  { clear Hd. induction H as [|a b d H _ IH]; auto. apply IH. exact (end_steps _ _ _ He H' H). }
  destruct H1 as [|d b d' H1 _]; [reflexivity | destruct (dead_end _ _ Hd H1)].
Qed.
(* a restart whose walker dies has one result *)
Lemma cycle_det a y y' : cycle a y -> cycleA a y' -> y = y'.
Proof.
  intros [g t k T v n z t' c i _ Hs Hc Hc0 Hz Hn Hn1 _] H'. apply cycle_leaves in H' as (g' & t2 & o & E & Ho & ->).
  apply Ginj in E as [<- <-]. assert (Hd : dead (Cfg k T v n z t')) by (unfold dead; fields; lia).
  destruct Ho as [k2 T2 v2 n2 z2 t3 c2 i2 Hs2 Hc2 Hc3 Hz2 Hi2 _ | k2 T2 v2 n2 z2 g1 Hs2 Hz2 Hv2 _].
  - assert (E := steps_end _ _ _ Hs Hs2 Hd ltac:(intros x Hx; exfalso; eapply dead_end; [|exact Hx]; unfold dead; fields; lia)).
    injection E as <- <- <- <- <- <-. subst c c2. replace i2 with i by lia. reflexivity.
  - assert (E := steps_end _ _ _ Hs Hs2 Hd ltac:(intros x Hx; apply arrived_end; [unfold arrived; auto | exact Hx])).
    injection E as <- <- <- <- <- ->. exfalso. pose proof (Z2_eq n). pose proof (p4pos (n + 1)). lia.
Qed.
Lemma cycles_split m p a y : cyclesA (m + p) a y -> exists x, cyclesA m a x /\ cyclesA p x y.
Proof.
  revert a. induction m as [|m IH]; intros a H; [exists a; split; [constructor | exact H]|].
  cbn [Nat.add] in H. inversion H as [|? ? b ? H1 H2]; subst. destruct (IH _ H2) as (x & H3 & H4). exists x. split; [econstructor; eassumption | exact H4].
Qed.
Lemma cyclesA_trans m p a b c : cyclesA m a b -> cyclesA p b c -> cyclesA (m + p) a c.
Proof. induction 1; cbn [Nat.add]; [auto | econstructor; eauto]. Qed.
Lemma cycles_det m a y y' : cycles m a y -> cyclesA m a y' -> y = y'.
Proof.
  intros H. revert y'. induction H as [a | m a b y H1 _ IH]; intros y' H'; inversion H'; subst; [reflexivity|].
  apply IH. match goal with H2 : cycleA a ?b' |- _ => rewrite (cycle_det _ _ _ H1 H2); assumption end.
Qed.

(** 2^(k+1) restarts behind k full levels are one visit of the tape behind them. *)
Lemma visit_cycles ls N T0 w0 g t y : start ls -> next ls N T0 w0 -> 11 <= g ->
  cyclesA (2 ^ S (length ls)) (put ls (zeros ls) (G g :: t)) y -> exists b, y = put ls (zeros ls) b /\ visit N T0 w0 (G g :: t) b.
Proof.
  intros Hl (K & He & _ & [K0 HK] & _ & H) Hg Hy. pose proof He as (HN & _ & Hw0 & _). cbn [put] in Hy.
  replace (2 ^ S (length ls))%nat with ((2 ^ S (length ls) - 1) + 1)%nat in Hy
    by (pose proof (Nat.pow_nonzero 2 (S (length ls)) ltac:(discriminate)); lia).
  apply cycles_split in Hy as (x & Hx & Hy). rewrite <- (cycles_det _ _ _ _ (count_up ls g t Hl Hg) Hx) in Hy.
  inversion Hy as [|? ? y1 ? Hy1 Hy2]; subst. inversion Hy2; subst. clear Hy Hy2 Hx.
  destruct (H g t Hg) as [(t0 & E & Hs) _]. rewrite E in Hy1.
  apply cycle_leaves in Hy1 as (g' & t' & out & E' & Ho & ->). apply Ginj in E' as [<- <-].
  apply (leaves_steps _ _ _ Hs) in Ho. unfold At in Ho. rewrite <- (app_nil_r (1320 :: K0)) in Ho.
  apply leaves_unframe in Ho as (o1 & -> & Ho). fold (At [] T0 w0 N (g - 11) t) in Ho.
  assert (Hr := Ho). apply leaves_reach in Hr as (g1 & t1 & -> & Hr); [|unfold At; fields; lia | reflexivity]. unfold reach, At in Hr. fields.
  exists (G (g1 - (T0 - 3 * N - 14)) :: t1). split; [|exists g, t, g1, t1; auto]. cbn [put].
  destruct (H (g1 - (T0 - 3 * N - 14)) t1 ltac:(lia)) as [_ <-].
  replace (g1 - (T0 - 3 * N - 14) + (T0 - 3 * N - 14)) with g1 by lia. reflexivity.
Qed.
Lemma visit_out N T0 w0 a b : entry N w0 -> visit N T0 w0 a b -> wide 11 b.
Proof.
  intros (HN & _ & Hw0 & _) (g & t & g1 & t1 & _ & -> & _ & Ho). cbn [wide].
  apply leaves_reach in Ho as (g' & t' & E & Hr); [|unfold At; fields; lia | reflexivity]. apply Ginj in E as [<- _].
  unfold reach, At in Hr. fields. lia.
Qed.
Lemma visits_cycles ls N T0 w0 : start ls -> next ls N T0 w0 -> forall m a y, wide 11 a ->
  cyclesA (m * 2 ^ S (length ls)) (put ls (zeros ls) a) y -> exists b, y = put ls (zeros ls) b /\ visits N T0 w0 m a b /\ wide 11 b.
Proof.
  intros Hl Hn m. induction m as [|m IH]; intros a y Ha Hy.
  - cbn [Nat.mul] in Hy. inversion Hy; subst. exists a. split; [reflexivity|]. split; [constructor | exact Ha].
  - replace (S m * 2 ^ S (length ls))%nat with (m * 2 ^ S (length ls) + 2 ^ S (length ls))%nat in Hy by lia.
    apply cycles_split in Hy as (x & Hx & Hy). destruct (IH a x Ha Hx) as (b & -> & Hv & Hb).
    destruct b as [|[g|] t]; [destruct Hb | | destruct Hb].
    destruct (visit_cycles ls N T0 w0 g t y Hl Hn Hb Hy) as (c & -> & Hc). exists c. split; [reflexivity|].
    split; [econstructor; eassumption|]. destruct Hn as (_ & He & _). exact (visit_out _ _ _ _ _ He Hc).
Qed.

(** ** The law.  Behind k full levels stands any tape G g :: t whatever.  If the machine gets through the restarts at all
    (no walker meets a failed condition), then after s + 2m visits, 2^(k+1) restarts each, the next level stands there with m
    exact odd marks, up to the lh l + 1 of a full level; s = 1, or 2 when g is short.  Only first gaps close to the
    level's own lead gap (2 w0 - 2N < g < 2 w0 + 4N + 21) are left out. *)
Theorem level_emerges ls : start ls -> exists N w0 l, start (ls ++ [l]) /\ lN l = N /\ N + 3 = 2 ^ (Z.of_nat (length ls) + 4) /\
  forall g t s m y, 11 <= g -> (s = 1%nat /\ 2 * w0 + 4 * N + 21 <= g) \/ (s = 2%nat /\ g <= 2 * w0 - 2 * N) -> (m <= S (lh l))%nat ->
    cyclesA ((2 * m + s) * 2 ^ S (length ls)) (tape_of ls (zeros ls) g t) y ->
    exists R, y = put ls (zeros ls) (odR N w0 m R) /\ wide (B N) R.
Proof.
  intros Hl. destruct (next_exists ls Hl) as (N & T0 & w0 & Hn). pose proof Hn as (K & He & HN & _ & Hs & _).
  destruct (level_exists N (Z.of_nat (length ls) + 4) T0 w0 ltac:(lia) HN He) as (h & T1 & w1 & _ & Hl2).
  specialize (Hl2 [] (lv_nil _ _ _)). exists N, w0, (Lev N (S h) T0 w0 (T1 - 3 * (2 * N + 3) - 14)). cbn [lh lN].
  assert (Hfull : full N (S h)) by (inversion Hl2; assumption).
  assert (Hfit := full_fits N (Z.of_nat (length ls) + 4) _ ltac:(lia) HN Hfull).
  split; [apply Hs, Hl2|]. split; [reflexivity|]. split; [exact HN|]. intros g t s m y Hg Hs1 Hm Hy.
  destruct (visits_cycles ls N T0 w0 Hl Hn _ (G g :: t) y Hg Hy) as (b & -> & Hv & _).
  destruct (visits_marks N T0 w0 (G g :: t) He s) with (m := m) (b := b) as (R & -> & HR);
    [|intros j Hj; apply Hfit; lia | exact Hv | exists R; auto].
  exact (first_visits _ _ _ _ _ _ He Hs1).
Qed.
End Emerge.
(** without absorptions: the restarts of the round model as in NearEnd.v *)
Lemma cycles_pure m a y : @cyclesA pure m a y -> cycles m a y.
Proof. induction 1 as [|m a b c H _ IH]; [constructor|]. econstructor; [|exact IH]. destruct H as [a y H|]; [exact H | contradiction]. Qed.
Print Assumptions level_emerges.
