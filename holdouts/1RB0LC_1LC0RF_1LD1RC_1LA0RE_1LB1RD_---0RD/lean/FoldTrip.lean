import FoldWord

/-!
# One round trip of the fast run is a run of the machine

`trip_ok`: for every tape made of the cells `L`, a word of letters, and the cells `R`, with blank tape on both sides, and for
every nonempty middle part of the word.  `Mg N c d` says that the runs from `c` and `d` meet, the one from `c` after at least
`N` more steps.  This is used instead of "`c` leads to `d`" because `relL` takes back letters that the head has just passed.
-/

namespace H174142
namespace Fold
open TM

/-! ## Configurations -/

theorem app_app' (v w : List Bool) (s : Tape) : app (v ++ w) s = app v (app w s) := (app_app v w s).symm

/-- The cells of a word. -/
def lets (w : List Bool) : List Bool := w.flatMap let4

theorem lets_append (v w : List Bool) : lets (v ++ w) = lets v ++ lets w := List.flatMap_append

/-- `b` steps lead from `d` to a configuration that `a` steps lead to from `c`, with `a ≥ N + b`. -/
def Mg (N : Int) (c d : Config) : Prop := ∃ a b e, steps a c = some e ∧ steps b d = some e ∧ N + b ≤ a

theorem Mg.of_steps {n : Nat} {c d : Config} (h : steps n c = some d) : Mg n c d :=
  ⟨n, 0, d, h, rfl, by omega⟩

theorem steps_split {a b : Nat} {c d : Config} (h : steps (a + b) c = some d) :
    ∃ e, steps a c = some e ∧ steps b e = some d := by
  induction a generalizing c with
  | zero => exact ⟨c, rfl, by rwa [Nat.zero_add] at h⟩
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    simp only [steps, TM.steps] at h ⊢
    cases hs : TM.step trans c with
    | none => simp [hs] at h
    | some c' => simp only [hs] at h ⊢; exact ih h

theorem Mg.trans {M N : Int} {c d e : Config} (h1 : Mg M c d) (h2 : Mg N d e) : Mg (M + N) c e := by
  obtain ⟨a, b, x, ha, hb, h⟩ := h1
  obtain ⟨a', b', y, ha', hb', h'⟩ := h2
  rcases Nat.le_total b a' with hl | hl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨z, hz, hz'⟩ := steps_split ha'
    have : z = x := Option.some.inj (hz.symm.trans hb)
    subst this
    exact ⟨a + k, b', y, steps_seq H174142.trans ha hz', hb', by omega⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨z, hz, hz'⟩ := steps_split hb
    have : z = y := Option.some.inj (hz.symm.trans ha')
    subst this
    exact ⟨a, b' + k, x, ha, steps_seq H174142.trans hb' hz', by omega⟩

theorem Mg.mono {M N : Int} {c d : Config} (h : Mg M c d) (hn : N ≤ M) : Mg N c d := by
  obtain ⟨a, b, e, h1, h2, h3⟩ := h; exact ⟨a, b, e, h1, h2, by omega⟩

/-- `c` leads to `d` in at least `n` steps. -/
def To (n : Nat) (c d : Config) : Prop := ∃ m, n ≤ m ∧ steps m c = some d

theorem To.refl (c : Config) : To 0 c c := ⟨0, Nat.le_refl _, rfl⟩
theorem To.trans {m n : Nat} {c d e : Config} (h1 : To m c d) (h2 : To n d e) : To (m + n) c e := by
  obtain ⟨a, ha, h1⟩ := h1; obtain ⟨b, hb, h2⟩ := h2
  exact ⟨a + b, by omega, steps_seq H174142.trans h1 h2⟩
theorem To.cons {n : Nat} {c d e : Config} (h1 : step c = some d) (h2 : To n d e) : To n c e := by
  obtain ⟨b, hb, h2⟩ := h2
  exact ⟨b + 1, by omega, (steps_succ_of_step H174142.trans b h1).trans h2⟩
theorem To.mg {n : Nat} {c d : Config} (h : To n c d) : Mg n c d := by
  obtain ⟨m, hm, h⟩ := h; exact (Mg.of_steps h).mono (by omega)

/-! ## The pass to the right -/

/-- What a letter becomes, nearest cell first (that is, read from right to left). -/
def out (s b : Bool) : List Bool :=
  match s, b with
  | true, false => [true, false, true, false]
  | true, true => [true, true, true, false]
  | false, false => [true, true, true, true]
  | false, true => [true, false, true, true]

/-- The left tape after a pass over a word. -/
def outs : Bool → List Bool → Tape → Tape
  | _, [], l => l
  | s, b :: w, l => outs (xor s b) w (app (out s b) l)

theorem right1 (s b : Bool) (l r : Tape) :
    ∃ m, 4 ≤ m ∧ m ≤ 8 ∧ steps m ⟨l, app (let4 b) r, dc s⟩ = some ⟨app (out s b) l, r, dc (xor s b)⟩ := by
  cases s <;> cases b
  · exact ⟨4, by omega, by omega, rfl⟩
  · exact ⟨6, by omega, by omega, rfl⟩
  · exact ⟨4, by omega, by omega, rfl⟩
  · exact ⟨8, by omega, by omega, rfl⟩

theorem right : ∀ (w : List Bool) (s : Bool) (l r : Tape),
    To (4 * w.length) ⟨l, app (lets w) r, dc s⟩ ⟨outs s w l, r, dc (pa s w)⟩
  | [], _, _, _ => To.refl _
  | b :: w, s, l, r => by
    obtain ⟨m, h1, _, h⟩ := right1 s b l (app (lets w) r)
    have := To.trans ⟨m, h1, h⟩ (right w (xor s b) (app (out s b) l) r)
    rw [lets, List.flatMap_cons, app_app']
    obtain ⟨k, hk, h⟩ := this
    exact ⟨k, by simp only [List.length_cons]; omega, h⟩

/-! ## The pass to the left -/

theorem left1 (m s b : Bool) (l r : Tape) :
    To 8 ⟨app (out s b) (cons true l), app (modeIn m (xor s b)).1 r, (modeIn m (xor s b)).2⟩
      ⟨cons true l, app (modeIn m s).1 (app (let4 (xor s b)) r), (modeIn m s).2⟩ := by
  cases m <;> cases s <;> cases b
  · exact ⟨32, by omega, rfl⟩
  · exact ⟨8, by omega, rfl⟩
  · exact ⟨8, by omega, rfl⟩
  · exact ⟨32, by omega, rfl⟩
  · exact ⟨20, by omega, rfl⟩
  · exact ⟨8, by omega, rfl⟩
  · exact ⟨8, by omega, rfl⟩
  · exact ⟨20, by omega, rfl⟩

theorem out_true (s b : Bool) (l : Tape) : ∃ X, app (out s b) l = cons true X := by
  cases s <;> cases b <;> exact ⟨_, rfl⟩

theorem outs_true : ∀ (w : List Bool) (s : Bool) (l : Tape), ∃ X, outs s w (cons true l) = cons true X
  | [], _, l => ⟨l, rfl⟩
  | b :: w, s, l => by
    obtain ⟨X, h⟩ := out_true s b (cons true l)
    simp only [outs, h]; exact outs_true w _ X

theorem left (m : Bool) (r : Tape) : ∀ (w : List Bool) (s : Bool) (l : Tape),
    To (8 * w.length) ⟨outs s w (cons true l), app (modeIn m (pa s w)).1 r, (modeIn m (pa s w)).2⟩
      ⟨cons true l, app (modeIn m s).1 (app (lets (sc s w)) r), (modeIn m s).2⟩
  | [], _, _ => To.refl _
  | b :: w, s, l => by
    obtain ⟨X, h⟩ := out_true s b (cons true l)
    have h1 := left m r w (xor s b) X
    rw [← h] at h1
    obtain ⟨k, hk, h⟩ := h1.trans (left1 m s b l (app (lets (sc (xor s b) w)) r))
    simp only [sc, lets, List.flatMap_cons, app_app']
    exact ⟨k, by simp only [List.length_cons]; omega, h⟩

/-! ## The left end -/

theorem To.of_step {c d e : Config} (h1 : step c = some d) (h2 : To 0 d e) : To 0 c e := To.cons h1 h2

theorem runL_ok (X : Tape) : ∀ (f : Nat) (l r : List Bool) (q : St) (l' : List Bool) (q' : St),
    runL f l r q = .out l' q' → To 0 ⟨app l blank, app r X, q⟩ ⟨app l' blank, X, q'⟩ := by
  intro f
  induction f with
  | zero => intro l r q l' q' h; simp [runL] at h
  | succ f ih =>
    intro l r q l' q' h
    match r with
    | [] => simp only [runL, ZR.out.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact To.refl _
    | c :: r =>
      cases q <;> cases c <;> simp only [runL] at h <;>
        first
          | (exact absurd h (by simp))
          | (exact To.of_step rfl (ih _ _ _ _ _ h))
          | (cases l with
             | nil =>
               refine To.of_step (d := ⟨blank, _, _⟩) rfl ?_
               exact ih _ _ _ _ _ h
             | cons a l => exact To.of_step rfl (ih _ _ _ _ _ h))

theorem den_cons {u : W} (h : u.n ≠ 0) : u.den = u.x.testBit 0 :: (u.drop 1).den := by
  obtain ⟨n, x⟩ := u
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rfl

theorem goL_ok (Y : Tape) : ∀ (f : Nat) (l r : List Bool) (q : St) (u : W) (l' : List Bool) (s' : Bool) (u' : W),
    goL f l r q u = some (l', s', u') →
      To 0 ⟨app l blank, app r (app (lets u.den) Y), q⟩ ⟨app l' blank, app (lets u'.den) Y, dc s'⟩ := by
  intro f
  induction f with
  | zero => intro l r q u l' s' u' h; simp [goL] at h
  | succ f ih =>
    intro l r q u l' s' u' h
    simp only [goL] at h
    split at h
    · exact absurd h (by simp)
    · next l1 q1 h1 =>
      have a := runL_ok (app (lets u.den) Y) _ _ _ _ _ _ h1
      split at h
      · next hq =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have : dc (q1 == .D) = q1 := by cases q1 <;> first | rfl | (simp at hq)
        rw [this]; exact a
      · split at h
        · exact absurd h (by simp)
        · next hn =>
          have b := ih _ _ _ _ _ _ _ h
          have e : lets u.den = let4 (u.x.testBit 0) ++ lets (u.drop 1).den := by rw [den_cons hn]; rfl
          rw [e, app_app'] at a ⊢
          exact To.trans (m := 0) (n := 0) a b

theorem relL_ok (Y : Tape) : ∀ (f : Nat) (l : List Bool) (s : Bool) (u : W) (l' : List Bool) (s' : Bool) (u' : W),
    relL f l s u = (l', s', u') → ∃ m : Nat, (m : Int) ≤ 8 * ((u'.n : Int) - u.n) ∧
      steps m ⟨app l' blank, app (lets u'.den) Y, dc s'⟩ = some ⟨app l blank, app (lets u.den) Y, dc s⟩ := by
  intro f
  induction f with
  | zero =>
    intro l s u l' s' u' h
    simp only [relL, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨0, by omega, rfl⟩
  | succ f ih =>
    intro l s u l' s' u' h
    have key : ∀ (b s0 : Bool) (l0 : List Bool), xor s0 b = s → l = out s0 b ++ l0 →
        relL f l0 s0 (W.cat ⟨1, if b then 1 else 0⟩ u) = (l', s', u') → ∃ m : Nat, (m : Int) ≤ 8 * ((u'.n : Int) - u.n) ∧
        steps m ⟨app l' blank, app (lets u'.den) Y, dc s'⟩ = some ⟨app l blank, app (lets u.den) Y, dc s⟩ := by
      intro b s0 l0 hs hl h
      obtain ⟨m, hm, e⟩ := ih _ _ _ _ _ _ h
      obtain ⟨k, _, hk, e'⟩ := right1 s0 b (app l0 blank) (app (lets u.den) Y)
      subst hs hl
      have hd : (W.cat ⟨1, if b then 1 else 0⟩ u).den = b :: u.den := by
        rw [den_cat]; cases b <;> rfl
      rw [hd, show lets (b :: u.den) = let4 b ++ lets u.den from rfl, app_app'] at e
      rw [app_app']
      refine ⟨m + k, ?_, steps_seq H174142.trans e e'⟩
      have : (W.cat ⟨1, if b then 1 else 0⟩ u).n = 1 + u.n := rfl
      rw [this] at hm; omega
    simp only [relL] at h
    split at h
    · exact key false true _ rfl rfl h
    · exact key true true _ rfl rfl h
    · exact key false false _ rfl rfl h
    · exact key true false _ rfl rfl h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨0, by omega, rfl⟩

/-! ## The right end -/

theorem app_pad (r : List Bool) : app (pad r) blank = app r blank := by
  cases r with
  | nil => exact cons_false_blank
  | cons a r => rfl

theorem atMode_ok (X Y : Tape) {w : Bool} {l r : List Bool} {q : St} {m : Mode} {r' : List Bool}
    (h : atMode w l r q = some (m, r')) :
    (⟨app l X, app r Y, q⟩ : Config) = ⟨cons true X, app (modeIn m (!w)).1 (app r' Y), (modeIn m (!w)).2⟩ := by
  unfold atMode at h
  split at h
  · split at h
    · next hw =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := beq_iff_eq.1 hw
      subst this; simp only [modeIn, Bool.not_not]; rfl
    · exact absurd h (by simp)
  · split at h
    · next hw =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := beq_iff_eq.1 hw
      subst this; simp only [modeIn, Bool.not_not]; rfl
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem stepR_ok (X Y : Tape) {l r : List Bool} {q : St} {l' r' : List Bool} {q' : St}
    (h : stepR l r q = some (l', r', q')) :
    step ⟨app l X, app r Y, q⟩ = some ⟨app l' X, app r' Y, q'⟩ := by
  unfold stepR at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · next e =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [step, TM.step, app, cons_zero, e]; rfl
    · next e =>
      split at h
      · exact absurd h (by simp)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [step, TM.step, app, cons_zero, e]; rfl

theorem runR_ok (X : Tape) : ∀ (f : Nat) (w : Bool) (l r : List Bool) (q : St) (m : Mode) (r' : List Bool),
    runR f w l r q = some (m, r') →
      To 0 ⟨app l X, app r blank, q⟩ ⟨cons true X, app (modeIn m (!w)).1 (app r' blank), (modeIn m (!w)).2⟩ := by
  intro f
  induction f with
  | zero => intro w l r q m r' h; simp [runR] at h
  | succ f ih =>
    intro w l r q m r' h
    rw [← app_pad r]
    simp only [runR] at h
    split at h
    · next e =>
      rw [h] at e; rw [atMode_ok X blank e]; exact To.refl _
    · split at h
      · exact absurd h (by simp)
      · next e => exact To.of_step (stepR_ok X blank e) (ih _ _ _ _ _ _ h)

theorem den_snoc {v : W} (h : v.n ≠ 0) : v.den = (v.take (v.n - 1)).den ++ [v.x.testBit (v.n - 1)] := by
  rw [den_split (a := v) (k := v.n - 1) (by omega)]
  congr 1
  simp only [W.den, W.drop, show v.n - (v.n - 1) = 1 by omega, bits]
  rw [Nat.testBit_shiftRight]; rfl

theorem goR_ok : ∀ (f : Nat) (s : Bool) (r : List Bool) (v : W) (m : Mode) (r' : List Bool) (v' : W),
    goR f s r v = some (m, r', v') → v'.n ≤ v.n ∧ ∃ e, v.den = v'.den ++ e ∧ ∀ (X : Tape) (s0 : Bool), pa s0 v.den = s →
      To 0 ⟨cons true X, app (lets e) (app r blank), dc (pa s0 v'.den)⟩
        ⟨cons true X, app (modeIn m (pa s0 v'.den)).1 (app r' blank), (modeIn m (pa s0 v'.den)).2⟩ := by
  intro f
  induction f with
  | zero => intro s r v m r' v' h; simp [goR] at h
  | succ f ih =>
    intro s r v m r' v' h
    simp only [goR] at h
    split at h
    · next e =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨Nat.le_refl _, [], (List.append_nil _).symm, fun X s0 hs => ?_⟩
      have := runR_ok X _ _ _ _ _ _ _ e
      rw [Bool.not_not] at this
      rw [hs]; exact this
    · split at h
      · exact absurd h (by simp)
      · next hn =>
        obtain ⟨hl, e, he, H⟩ := ih _ _ _ _ _ _ h
        have hd := den_snoc hn
        refine ⟨Nat.le_trans hl (Nat.sub_le _ _), e ++ [v.x.testBit (v.n - 1)], ?_, fun X s0 hs => ?_⟩
        · rw [hd, he, List.append_assoc]
        · have := H X s0 (by
            rw [hd, pa_append] at hs
            simp only [pa] at hs
            rw [← hs]; cases pa s0 (v.take (v.n - 1)).den <;> cases v.x.testBit (v.n - 1) <;> rfl)
          rw [lets_append, app_app']
          rw [app_app'] at this
          exact this

theorem relR_ok (Y : Tape) : ∀ (f : Nat) (r : List Bool) (v : W) (r' : List Bool) (v' : W), relR f r v = (r', v') →
    app (lets v.den) (app r Y) = app (lets v'.den) (app r' Y) := by
  intro f
  induction f with
  | zero => intro r v r' v' h; simp only [relR, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | succ f ih =>
    intro r v r' v' h
    simp only [relR] at h
    split at h
    · next a c r =>
      rw [← ih _ _ _ _ h, den_cat, lets_append, app_app']
      cases a <;> rfl
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-! ## One round trip -/

def cf (S : Sy) (m : List Bool) : Config :=
  ⟨app S.L blank, app (lets (S.u.den ++ (m ++ S.v.den))) (app S.R blank), dc S.s⟩

theorem pa_xor : ∀ (m : List Bool) (s : Bool), pa s m = xor s (pa false m)
  | [], s => (Bool.xor_false s).symm
  | b :: m, s => by
    simp only [pa, Bool.false_xor]
    rw [pa_xor m (xor s b), pa_xor m b, Bool.xor_assoc]

theorem trip_ok {S T : Sy} (h : trip S = some T) (m : List Bool) (hm : m ≠ []) (hf : pa false m = S.F.testBit 0) :
    Mg (T.t - S.t + 12 * ((m.length - 1 : Nat) : Int)) (cf S m)
      (cf T (sc (xor (S.F.testBit 0) (T.F.testBit 0)) m)) := by
  unfold trip at h
  simp only [pa_pre] at h
  split at h
  · exact absurd h (by simp)
  · next hL =>
  split at h
  · exact absurd h (by simp)
  · next md r1 v1 hR =>
  split at h
  · exact absurd h (by simp)
  · next l1 s1 u1 hG =>
  simp only [Option.some.injEq] at h
  obtain ⟨L, s, u, F, v, R, t⟩ := S
  dsimp only at hL hR hG h hf
  obtain ⟨L, rfl⟩ : ∃ L', L = true :: L' := by
    cases L with
    | nil => simp at hL
    | cons a L => cases a <;> simp at hL; exact ⟨L, rfl⟩
  have hs2 : xor (pa s u.den) (F.testBit 0) = pa (pa s u.den) m := by rw [pa_xor m, hf]
  rw [hs2] at hR h
  obtain ⟨hv, e, he, H⟩ := goR_ok _ _ _ _ _ _ _ hR
  rcases hA : relR 1000000 r1 ((pre (pa (pa s u.den) m) v).take v1.n) with ⟨r2, v2⟩
  rcases hB : relL 1000000 l1 s1 u1 with ⟨l2, s3, u2⟩
  rw [hA, hB] at h
  subst h
  have hA := relR_ok blank _ _ _ _ _ hA
  have hd : ((pre (pa (pa s u.den) m) v).take v1.n).den = sc (pa (pa s u.den) m) v1.den := by
    rw [den_take (by exact hv), den_pre, he, sc_append]
    exact List.take_left' (by rw [sc_length, den_length])
  rw [hd] at hA
  have hF : ((if pa (pa s u.den) m = true then 1 else 0 : Nat)).testBit 0 = pa (pa s u.den) m := by
    cases pa (pa s u.den) m <;> rfl
  have hp : xor (F.testBit 0) ((if pa (pa s u.den) m = true then 1 else 0 : Nat).testBit 0) = pa s u.den := by
    rw [hF, ← hs2]; cases pa s u.den <;> cases F.testBit 0 <;> rfl
  simp only [cf]
  rw [hp]
  -- the word that the head crosses
  have hw : pa s (u.den ++ (m ++ v1.den)) = pa (pa (pa s u.den) m) v1.den := by rw [pa_append, pa_append]
  have a1 := right (u.den ++ (m ++ v1.den)) s (cons true (app L blank)) (app (lets e) (app R blank))
  obtain ⟨X, hX⟩ := outs_true (u.den ++ (m ++ v1.den)) s (app L blank)
  have a2 := H X (pa (pa s u.den) m) rfl
  rw [hw, hX] at a1
  have a3 := left md (app r1 blank) (u.den ++ (m ++ v1.den)) s (app L blank)
  rw [hw, hX] at a3
  have a4 := goL_ok (app (lets (sc (pa s u.den) m)) (app (lets (sc (pa (pa s u.den) m) v1.den)) (app r1 blank)))
    _ _ _ _ _ _ _ _ hG
  rw [den_pre] at a4
  rw [sc_append, sc_append] at a3
  simp only [lets_append, app_app'] at a3
  obtain ⟨b, hb, a5⟩ := relL_ok (app (lets (sc (pa s u.den) m)) (app (lets (sc (pa (pa s u.den) m) v1.den)) (app r1 blank)))
    _ _ _ _ _ _ _ hB
  obtain ⟨a, ha, a6⟩ := ((a1.trans a2).trans a3).trans a4
  simp only [lets_append, app_app', he] at a6 ⊢
  rw [hA] at a6 a5
  refine ⟨a, b, _, a6, a5, ?_⟩
  simp only [List.length_append, den_length] at ha
  have := List.length_pos_iff.2 hm
  omega

end Fold
end H174142
