import QueueRun

/-!
# The program is right

Every function of `QueueRun.lean` moves the machine from the tape that its input describes to the tape that its output describes.
-/

namespace H21414

open TM

theorem rg0 {c c' : Config} {n : Nat} (h : steps n c = some c') : Rg c c' 0 := ⟨n, Nat.zero_le _, h⟩
theorem rgt {a b c : Config} {n : Nat} (h : Rg a b 0) (h' : Rg b c n) : Rg a c n := ReachGe.mono trans (h.trans trans h') (by omega)

/-! ### Cells -/

/-- the configuration that the result of a run stands for, between the tapes `l` and `r` -/
def Fits (c : Config) (l r : Tape) : Out → Prop
  | .right q A => Rg c ⟨app A l, r, q⟩ 0
  | .left q X => Rg c (lft l (app X r) q) 0
  | .more q A X => Rg c ⟨app A l, app X r, q⟩ 0
  | .halt => True

theorem Fits.trans {a b : Config} {l r : Tape} {o : Out} (h : Rg a b 0) (h' : Fits b l r o) : Fits a l r o := by
  cases o with
  | halt => trivial
  | _ => exact rgt h h'

theorem st1_spec (q : St) (A X : List Bool) (l r : Tape) : Fits ⟨app A l, app X r, q⟩ l r (st1 q A X) := by
  cases X with
  | nil => exact ReachGe.refl _ _
  | cons b X =>
    cases q <;> cases b <;> first
      | trivial
      | exact rg0 (n := 1) rfl
      | (cases A <;> exact rg0 (n := 1) rfl)

theorem loc_spec (l r : Tape) (f : Nat) (q : St) (A X : List Bool) : Fits ⟨app A l, app X r, q⟩ l r (loc f q A X) := by
  induction f, q, A, X using loc.induct with
  | case1 q A X => exact ReachGe.refl _ _
  | case2 f A X ih => exact Fits.trans (rg0 (n := 4) rfl) ih
  | case3 f A X ih => exact Fits.trans (rg0 (n := 6) rfl) ih
  | case4 f q A X h1 h2 q' A' X' h ih =>
    rw [loc, h]
    · have := st1_spec q A X l r
      rw [h] at this
      exact Fits.trans this ih
    · exact h1
    · exact h2
  | case5 f q A X h1 h2 h =>
    have := st1_spec q A X l r
    rw [loc]
    · split
      · rename_i h'; exact absurd h' (h _ _ _)
      · exact this
    · exact h1
    · exact h2

theorem zeros_blank : app zeros blank = blank := by
  funext n
  have : ∀ (k n : Nat), app (List.replicate k false) blank n = false := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih => intro n; cases n with
      | zero => rfl
      | succ n => exact ih n
  exact this 32 n

/-- the head on the blank tape left of everything -/
theorem lft_blank (R : Tape) (q : St) : lft blank R q = ⟨app zeros blank, cons false R, q⟩ := by rw [zeros_blank]; rfl

/-! ### Pieces as lists -/

theorem app_l8 : ∀ (u : Nat) (R : List Bool) (r : Tape), app (l8 u R) r = rep u w8 (app R r)
  | 0, _, _ => rfl
  | u + 1, R, r => by show app w8 (app (l8 u R) r) = _; rw [app_l8 u R r]; rfl

theorem app_lpc (u : Nat) (R : List Bool) (r : Tape) : app (lpc u R) r = pc u (app R r) := by
  show app [false, true, false, true, true, false, true] (app (l8 u R) r) = _
  rw [app_l8]; rfl

theorem app_lc8 : ∀ (u : Nat) (r : Tape), app (lc8 u) r = ch u r
  | 0, _ => rfl
  | u + 1, r => by show app c8 (app (lc8 u) r) = _; rw [app_lc8 u r]; rfl

theorem l8_succ : ∀ (v : Nat) (X : List Bool), l8 (v + 1) X = l8 v (l8 1 X)
  | 0, _ => rfl
  | v + 1, X => by show _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: l8 (v + 1) X = _; rw [l8_succ v X]; rfl

theorem cnt_spec (R : List Bool) (v u : Nat) (R' : List Bool) (h : cnt R v = (u, R')) : l8 v R = l8 u R' := by
  induction R, v using cnt.induct with
  | case1 R v ih =>
    rw [cnt] at h
    exact (l8_succ v R).symm.trans (ih h)
  | case2 R v hn =>
    rw [cnt] at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · exact hn

/-! ### The queue -/

def Q.l (m : Q) : List Nat := m.fr ++ m.bk.reverse

structure Q.Ok (m : Q) : Prop where
  hn : m.n = m.l.length
  hs : m.s = m.l.sum

theorem popF_spec {m m' : Q} {u : Nat} (h : m.Ok) (e : popF m = some (u, m')) : m'.Ok ∧ m.l = u :: m'.l := by
  obtain ⟨hn, hs⟩ := h
  unfold popF at e
  split at e
  · rename_i v fr hf
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hl : m.l = v :: (fr ++ m.bk.reverse) := by simp [Q.l, hf]
    rw [hl] at hn hs
    simp only [List.length_cons, List.sum_cons] at hn hs
    exact ⟨⟨by simp only [Q.l]; omega, by simp only [Q.l]; omega⟩, hl⟩
  · rename_i hf
    dsimp only at e
    split at e
    · rename_i v fr hv
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hl : m.l = v :: (fr ++ (m.bk.take (m.bk.length / 2)).reverse) := by
        rw [← List.cons_append, ← hv, ← List.reverse_append, List.take_append_drop]; simp [Q.l, hf]
      rw [hl] at hn hs
      simp only [List.length_cons, List.sum_cons] at hn hs
      exact ⟨⟨by simp only [Q.l]; omega, by simp only [Q.l]; omega⟩, hl⟩
    · cases e

theorem popB_spec {m m' : Q} {u : Nat} (h : m.Ok) (e : popB m = some (u, m')) : m'.Ok ∧ m.l = m'.l ++ [u] := by
  obtain ⟨hn, hs⟩ := h
  unfold popB at e
  split at e
  · rename_i v bk hf
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hl : m.l = (m.fr ++ bk.reverse) ++ [v] := by simp [Q.l, hf]
    rw [hl] at hn hs
    simp only [List.length_append, List.length_cons, List.length_nil, List.sum_append, List.sum_cons, List.sum_nil] at hn hs
    exact ⟨⟨by simp only [Q.l, List.length_append]; omega, by simp only [Q.l, List.sum_append]; omega⟩, hl⟩
  · rename_i hf
    dsimp only at e
    split at e
    · rename_i v bk hv
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hd : m.fr.drop (m.fr.length / 2) = bk.reverse ++ [v] := by
        rw [← List.reverse_reverse (m.fr.drop _), hv, List.reverse_cons]
      have hl : m.l = (m.fr.take (m.fr.length / 2) ++ bk.reverse) ++ [v] := by
        rw [List.append_assoc, ← hd, List.take_append_drop]; simp [Q.l, hf]
      rw [hl] at hn hs
      simp only [List.length_append, List.length_cons, List.length_nil, List.sum_append, List.sum_cons, List.sum_nil] at hn hs
      exact ⟨⟨by simp only [Q.l, List.length_append]; omega, by simp only [Q.l, List.sum_append]; omega⟩, hl⟩
    · cases e

theorem Q.Ok.nil {m : Q} (h : m.Ok) (e : m.n = 0) : m.l = [] := List.eq_nil_of_length_eq_zero (by rw [← h.hn, e])

theorem pushB_spec {m : Q} (h : m.Ok) (u : Nat) : (pushB m u).Ok ∧ (pushB m u).l = m.l ++ [u] := by
  have hl : (pushB m u).l = m.l ++ [u] := by simp [Q.l, pushB]
  obtain ⟨hn, hs⟩ := h
  refine ⟨⟨?_, ?_⟩, hl⟩
  · rw [hl]; simp only [pushB, List.length_append, List.length_cons, List.length_nil]; omega
  · rw [hl]; simp only [pushB, List.sum_append, List.sum_cons, List.sum_nil]; omega

theorem grow_spec : ∀ (f : Nat) {m m' : Q} {R R' : List Bool}, m.Ok → grow f m R = (m', R') →
    m'.Ok ∧ rest m'.l (app R' blank) = rest m.l (app R blank)
  | 0, _, _, _, _, h, e => by
    simp only [grow, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨h, rfl⟩
  | f + 1, m, m', R, R', h, e => by
    have same : ∀ {m' : Q} {R' : List Bool}, (m, R) = (m', R') → m'.Ok ∧ rest m'.l (app R' blank) = rest m.l (app R blank) := by
      intro m' R' e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨h, rfl⟩
    unfold grow at e
    split at e
    · rename_i R1
      split at e
      rename_i u R2 hc
      split at e
      · split at e
        · exact same e
        · obtain ⟨h1, h2⟩ := pushB_spec h u
          obtain ⟨h3, h4⟩ := grow_spec f h1 e
          refine ⟨h3, h4.trans ?_⟩
          rw [h2, rest_snoc, ← app_lpc]
          have := cnt_spec _ _ _ _ hc
          rw [show R1 = l8 0 R1 from rfl, this]; rfl
      · exact same e
    · exact same e

/-! ### The two ends -/

theorem goR_spec (L : Tape) : ∀ (f : Nat) {q q' : St} {Y Z Z' : List Bool} {m m' : Q}, m.Ok → goR f q Y m Z = some (q', m', Z') →
    m'.Ok ∧ (m'.n = 0 ∨ q' = .A) ∧ Rg ⟨app Y (charged m.l L), app Z blank, q⟩ (lft (charged m'.l L) (app Z' blank) q') 0
  | 0, _, _, _, _, _, _, _, _, e => by cases e
  | f + 1, q, q', Y, Z, Z', m, m', h, e => by
    have hs := loc_spec (charged m.l L) blank 1000000 q Y Z
    unfold goR at e
    split at e
    · rename_i q1 Z1 hl
      rw [hl] at hs
      split at e
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨h, hc, hs⟩
      · split at e
        · rename_i u m1 hp
          obtain ⟨h1, h2⟩ := popB_spec h hp
          split at e
          · rename_i b Y1 hb
            obtain ⟨h3, h4, h5⟩ := goR_spec L f h1 e
            refine ⟨h3, h4, rgt hs ?_⟩
            have : charged m.l L = cons b (app Y1 (charged m1.l L)) := by
              rw [h2]
              have hc : ∀ (l : List Nat) (L : Tape), charged (l ++ [u]) L = ch u (charged l L) := by
                intro l; induction l with
                | nil => intro L; rfl
                | cons v l ih => intro L; exact ih _
              rw [hc, ← app_lc8, hb]; rfl
            rw [this]; exact h5
          · cases e
        · cases e
    · rename_i q1 Y1 hl
      rw [hl] at hs
      obtain ⟨h3, h4, h5⟩ := goR_spec L f h e
      refine ⟨h3, h4, rgt hs ?_⟩
      rw [zeros_blank] at h5; exact h5
    · rename_i q1 Y1 Z1 hl
      rw [hl] at hs
      obtain ⟨h3, h4, h5⟩ := goR_spec L f h e
      exact ⟨h3, h4, rgt hs h5⟩
    · cases e

theorem goC_spec : ∀ (f : Nat) {q : St} {A X R : List Bool} {m : Q} {t : Two}, m.Ok → goC f q A X m R = some t →
    t.m.Ok ∧ Rg ⟨app A blank, app X (moved m.l (app R blank)), q⟩ ⟨app t.A blank, app t.X (rest t.m.l (app t.R blank)), t.q⟩ 0
  | 0, _, _, _, _, _, _, _, e => by cases e
  | f + 1, q, A, X, R, m, t, h, e => by
    unfold goC at e
    split at e
    · rename_i a b
      simp only [Option.some.injEq] at e; subst e
      refine ⟨h, ?_⟩
      have : app [a, b, false, true, false, true, true, false] (moved m.l (app R blank)) = app [a, b] (rest m.l (app (lp6 R) blank)) := by
        show app [a, b] (app p6 _) = _
        rw [shift]; rfl
      rw [this]; exact ReachGe.refl _ _
    · have hs := st1_spec q A X blank (moved m.l (app R blank))
      split at e
      · rename_i hl
        rw [hl] at hs
        obtain ⟨h1, h2⟩ := goC_spec f h e
        exact ⟨h1, rgt hs h2⟩
      · rename_i hl
        rw [hl] at hs
        obtain ⟨h1, h2⟩ := goC_spec f h e
        refine ⟨h1, rgt hs ?_⟩
        rw [lft_blank]; exact h2
      · rename_i hl
        rw [hl] at hs
        split at e
        · rename_i hn
          simp only [Option.some.injEq] at e; subst e
          refine ⟨h, ?_⟩
          have hm := h.nil hn
          simp only [hm] at hs ⊢
          exact hs
        · split at e
          · rename_i u m1 hp
            obtain ⟨h1, h2⟩ := popF_spec h hp
            simp only [Option.some.injEq] at e; subst e
            refine ⟨h1, ?_⟩
            rw [h2, moved_cons] at hs
            rw [h2, moved_cons]
            show Rg _ ⟨_, cons true (app (l8 u []) _), _⟩ 0
            rw [app_l8]; exact hs
          · cases e
      · cases e

theorem goL_spec : ∀ (f : Nat) {q : St} {A X R : List Bool} {m : Q} {t : End}, m.Ok → goL f q A X m R = some t →
    t.m.Ok ∧ Rg ⟨app A blank, app X (rest m.l (app R blank)), q⟩ ⟨charged t.m.l (app t.A blank), app t.R blank, t.q⟩ t.c
  | 0, _, _, _, _, _, _, _, e => by cases e
  | f + 1, q, A, X, R, m, t, h, e => by
    have hs := loc_spec blank (rest m.l (app R blank)) 1000000 q A X
    have cross : ∀ (m : Q) (A : List Bool) (R : Tape), m.Ok → m.n % 2 = 0 →
        Rg ⟨app A blank, rest m.l R, .B⟩ ⟨charged m.l (app A blank), R, .B⟩ (cR m) := by
      intro m A R h hn
      have hn' : m.l.length % 2 = 0 := by rw [← h.hn]; exact hn
      refine ReachGe.mono trans (right_middle m.l (app A blank) R hn') ?_
      have := wR_ge m.l hn'
      rw [cR, h.hs, h.hn]; exact this
    unfold goL at e
    split at e
    · rename_i hl
      rw [hl] at hs
      obtain ⟨h1, h2⟩ := goL_spec f h e
      exact ⟨h1, rgt hs h2⟩
    · rename_i hl
      rw [hl] at hs
      obtain ⟨h1, h2⟩ := goL_spec f h e
      refine ⟨h1, rgt hs ?_⟩
      rw [lft_blank]; exact h2
    · rename_i hl
      rw [hl] at hs
      split at e
      · rename_i hn
        simp only [Option.some.injEq] at e; subst e
        refine ⟨h, ?_⟩
        have hm := h.nil hn
        simp only [hm] at hs ⊢
        exact hs
      · split at e
        · rename_i hq; subst hq
          split at e
          · rename_i hn
            simp only [Option.some.injEq] at e; subst e
            exact ⟨h, rgt hs (cross m _ _ h hn)⟩
          · rename_i hn
            split at e
            · rename_i u m1 hp
              obtain ⟨h1, h2⟩ := popB_spec h hp
              simp only [Option.some.injEq] at e; subst e
              refine ⟨h1, rgt hs ?_⟩
              have hn1 : m1.n % 2 = 0 := by
                have := h.hn; rw [h2, List.length_append, ← h1.hn] at this
                simp only [List.length_cons, List.length_nil] at this; omega
              rw [h2, rest_snoc, ← app_lpc]
              exact cross m1 _ _ h1 hn1
            · cases e
        · split at e
          · rename_i u m1 hp
            obtain ⟨h1, h2⟩ := popF_spec h hp
            obtain ⟨h3, h4⟩ := goL_spec f h1 e
            refine ⟨h3, rgt hs ?_⟩
            rw [h2]
            rw [app_lpc] at h4; exact h4
          · cases e
    · cases e

/-- the head at the right end, the middle charged -/
def cfgR (q : St) (A : List Bool) (m : Q) (R : List Bool) : Config := ⟨charged m.l (app A blank), app R blank, q⟩

theorem trip_spec {q : St} {A Z : List Bool} {m : Q} {t : End} (h : m.Ok) (e : trip q A m Z = some t) :
    t.m.Ok ∧ Rg (cfgR q A m Z) (cfgR t.q t.A t.m t.R) t.c := by
  unfold trip at e
  split at e
  · cases e
  rename_i q1 m1 Z1 h1
  obtain ⟨g1, g2, g3⟩ := goR_spec (app A blank) _ h h1
  split at e
  · cases e
  rename_i q2 A2 X2 m2 R2 h2
  split at e
  rename_i m3 R3 h3
  split at e
  · rename_i t' h4
    simp only [Option.some.injEq] at e; subst e
    -- back through the middle
    have k1 : Rg (lft (charged m1.l (app A blank)) (app Z1 blank) q1) (lft (app A blank) (moved m1.l (app Z1 blank)) q1) (cL m1) := by
      rcases g2 with g2 | rfl
      · have hm := g1.nil g2
        have hc : cL m1 = 0 := by rw [cL, g1.hs, g1.hn, hm]; rfl
        rw [hc, hm]; exact ReachGe.refl _ _
      · refine ReachGe.mono trans (left_middle _ _ _) ?_
        rw [wL_eq, cL, g1.hs, g1.hn]; exact Nat.le_refl _
    have k2 : m2.Ok ∧ Rg (lft (app A blank) (moved m1.l (app Z1 blank)) q1) ⟨app A2 blank, app X2 (rest m2.l (app R2 blank)), q2⟩ 0 := by
      cases A with
      | nil => exact goC_spec _ g1 h2
      | cons a A => exact goC_spec _ g1 h2
    obtain ⟨k3, k4⟩ := grow_spec _ k2.1 h3
    obtain ⟨k5, k6⟩ := goL_spec _ k3 h4
    refine ⟨k5, ?_⟩
    rw [k4] at k6
    refine ReachGe.mono trans ((g3.trans trans k1).trans trans (k2.2.trans trans k6)) ?_
    show t'.c + cL m1 ≤ _
    omega
  · cases e

theorem trips_spec (goal : Nat) : ∀ (f : Nat) (q : St) (A : List Bool) (m : Q) (R : List Bool) (t : Nat), m.Ok →
    Rg (blankCfg .A) (cfgR q A m R) t → trips goal f q A m R t = true → ∃ c, steps goal (blankCfg .A) = some c
  | 0, _, _, _, _, _, _, _, e => by cases e
  | f + 1, q, A, m, R, t, h, hr, e => by
    unfold trips at e
    split at e
    · rename_i hg
      exact ReachGe.runs trans (ReachGe.mono trans hr hg)
    · split at e
      · rename_i q1 A1 m1 R1 c h1
        obtain ⟨g1, g2⟩ := trip_spec h h1
        exact trips_spec goal f _ _ _ _ _ g1 (hr.trans trans g2) e
      · cases e

/-- If the program says so, the machine makes `goal` steps from blank tape without a halt. -/
theorem check_spec {goal fuel : Nat} (h : check goal fuel = true) : ∃ c, steps goal (blankCfg .A) = some c :=
  trips_spec goal fuel .A [] ⟨[], [], 0, 0⟩ [] 0 ⟨rfl, rfl⟩ (ReachGe.refl _ _) h

end H21414
