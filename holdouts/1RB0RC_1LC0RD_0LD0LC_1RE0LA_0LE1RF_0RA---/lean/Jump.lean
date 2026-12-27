import Rounds

/-! # Whole counter cycles at once

`Rounds.lean` and `TkTest.lean` give one sweep at a time.  Here a sweep that bounces at wall `j` (walls `1..j-1`
all in state 3) is joined with the whole cycle of the lower walls that follows it, as one move with additive gap
changes.  A move is a `JR`: the wall states after it, the change of `g0` and of each gap (`d`), the least value each
gap must have before it (`r`), and a lower bound on its steps (`n`).  `Sound` says what such a move means, and the
moves `F m` (a full cycle of the lowest `m` walls) and `Pj` (one bounce and the cycle below it) are sound by
induction on `m`. -/

namespace H144992
open List

def ReachN (a b : Config) (n : Nat) : Prop := ∃ t, n ≤ t ∧ steps t a = some b

theorem ReachN.tr {a b d : Config} {n m : Nat} (h1 : ReachN a b n) (h2 : ReachN b d m) : ReachN a d (n + m) := by
  obtain ⟨t1, l1, e1⟩ := h1; obtain ⟨t2, l2, e2⟩ := h2
  exact ⟨t1 + t2, by omega, TM.steps_seq trans e1 e2⟩

theorem ReachN.of1 {a b : Config} (h : Reach1 a b) : ReachN a b 1 := by
  obtain ⟨t, e⟩ := h; exact ⟨t + 1, by omega, e⟩

theorem ReachN.refl (a : Config) : ReachN a a 0 := ⟨0, Nat.le_refl _, rfl⟩

/-! ## Gap vectors -/

def updV : List Nat → List Int → List Nat
  | g :: v, x :: d => (g + x).toNat :: updV v d
  | _, _ => []

def addL : List Int → List Int → List Int
  | x :: a, y :: b => (x + y) :: addL a b
  | _, _ => []

def reqC : List Int → List Int → List Int → List Int
  | x :: ra, y :: rb, z :: da => max x (y - z) :: reqC ra rb da
  | _, _, _ => []

def valid : List Nat → List Int → Bool
  | g :: v, x :: r => decide (x ≤ g) && valid v r
  | [], [] => true
  | _, _ => false

def wfL : List Int → List Int → Bool
  | x :: r, y :: d => decide (0 ≤ x) && decide (0 ≤ x + y) && wfL r d
  | [], [] => true
  | _, _ => false

theorem valid_len : ∀ (v : List Nat) (r : List Int), valid v r = true → v.length = r.length
  | [], [], _ => rfl
  | g :: v, x :: r, h => by simp only [valid, Bool.and_eq_true] at h; simp [valid_len v r h.2]
  | [], _ :: _, h => by simp [valid] at h
  | _ :: _, [], h => by simp [valid] at h

theorem wfL_len : ∀ (r d : List Int), wfL r d = true → r.length = d.length
  | [], [], _ => rfl
  | x :: r, y :: d, h => by simp only [wfL, Bool.and_eq_true] at h; simp [wfL_len r d h.2]
  | [], _ :: _, h => by simp [wfL] at h
  | _ :: _, [], h => by simp [wfL] at h

theorem updV_len : ∀ (v : List Nat) (d : List Int), v.length = d.length → (updV v d).length = v.length
  | [], [], _ => rfl
  | g :: v, x :: d, h => by simp only [updV, length_cons]; rw [updV_len v d (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem addL_len : ∀ (a b : List Int), a.length = b.length → (addL a b).length = a.length
  | [], [], _ => rfl
  | x :: a, y :: b, h => by simp only [addL, length_cons]; rw [addL_len a b (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem valid_comp : ∀ (v : List Nat) (ra rb da : List Int), wfL ra da = true → rb.length = ra.length →
    valid v (reqC ra rb da) = true → valid v ra = true ∧ valid (updV v da) rb = true
  | [], [], [], [], _, _, _ => ⟨rfl, rfl⟩
  | g :: v, x :: ra, y :: rb, z :: da, hw, hl, h => by
    simp only [wfL, reqC, valid, updV, Bool.and_eq_true, decide_eq_true_eq] at hw h ⊢
    have := valid_comp v ra rb da hw.2 (by simpa using hl) h.2
    exact ⟨⟨by omega, this.1⟩, by omega, this.2⟩
  | [], [], _ :: _, _, _, hl, _ => by simp at hl
  | [], _ :: _, [], _, _, hl, _ => by simp at hl
  | _, [], [], _ :: _, hw, _, _ => by simp [wfL] at hw
  | _, _ :: _, _, [], hw, _, _ => by simp [wfL] at hw
  | [], _ :: _, _ :: _, _ :: _, _, _, h => by simp [reqC, valid] at h
  | _ :: _, [], _, _, _, _, h => by simp [reqC, valid] at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp [reqC, valid] at h

theorem upd_comp : ∀ (v : List Nat) (ra da db : List Int), valid v ra = true → wfL ra da = true →
    updV (updV v da) db = updV v (addL da db)
  | [], _, _, _, _, _ => by simp [updV]
  | _ :: _, _, [], _, _, _ => by simp [updV, addL]
  | _ :: _, _, _ :: _, [], _, _ => by simp [updV, addL]
  | g :: v, x :: ra, y :: da, z :: db, h, hw => by
    simp only [wfL, valid, updV, addL, Bool.and_eq_true, decide_eq_true_eq] at hw h ⊢
    rw [upd_comp v ra da db h.2 hw.2]; congr 1; omega
  | _ :: _, [], _ :: _, _ :: _, h, _ => by simp [valid] at h

theorem wfL_comp : ∀ (ra rb da db : List Int), wfL ra da = true → wfL rb db = true → rb.length = ra.length →
    wfL (reqC ra rb da) (addL da db) = true
  | [], [], [], [], _, _, _ => rfl
  | x :: ra, y :: rb, z :: da, u :: db, ha, hb, hl => by
    simp only [wfL, reqC, addL, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
    exact ⟨⟨by omega, by omega⟩, wfL_comp ra rb da db ha.2 hb.2 (by simpa using hl)⟩
  | [], _ :: _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, hl => by simp at hl
  | [], [], _ :: _, _, ha, _, _ => by simp [wfL] at ha
  | _ :: _, _, [], _, ha, _, _ => by simp [wfL] at ha
  | _, [], _, _ :: _, _, hb, _ => by simp [wfL] at hb
  | _, _ :: _, _, [], _, hb, _ => by simp [wfL] at hb

theorem updV_snoc : ∀ (v : List Nat) (d : List Int) (g : Nat), v.length = d.length →
    updV (v ++ [g]) (d ++ [0]) = updV v d ++ [g]
  | [], [], g, _ => by simp [updV]
  | x :: v, y :: d, g, h => by simp only [cons_append, updV]; rw [updV_snoc v d g (by simpa using h)]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem valid_snoc : ∀ (v : List Nat) (r : List Int) (g : Nat), valid (v ++ [g]) (r ++ [0]) = valid v r
  | [], [], g => by simp [valid]
  | x :: v, y :: r, g => by simp only [cons_append, valid]; rw [valid_snoc v r g]
  | [], y :: r, g => by cases r <;> simp [valid]
  | x :: v, [], g => by cases v <;> simp [valid]

theorem wfL_snoc : ∀ (r d : List Int), wfL (r ++ [0]) (d ++ [0]) = wfL r d
  | [], [] => by simp [wfL]
  | x :: r, y :: d => by simp only [cons_append, wfL]; rw [wfL_snoc r d]
  | [], y :: d => by cases d <;> simp [wfL]
  | x :: r, [] => by cases r <;> simp [wfL]

theorem updV_rep (e : List Int) (w : List Nat) : ∀ gs : List Nat,
    updV (gs ++ w) (replicate gs.length 0 ++ e) = gs ++ updV w e
  | [] => rfl
  | g :: gs => by simp only [cons_append, length_cons, replicate_succ, updV]; rw [updV_rep e w gs]; simp

theorem valid_rep_split (e : List Int) : ∀ (m : Nat) (w : List Nat), valid w (replicate m 0 ++ e) = true →
    ∃ gs w', w = gs ++ w' ∧ gs.length = m ∧ valid w' e = true
  | 0, w, h => ⟨[], w, rfl, rfl, h⟩
  | m + 1, [], h => by simp [valid] at h
  | m + 1, g :: w, h => by
    simp only [replicate_succ, cons_append, valid, Bool.and_eq_true] at h
    obtain ⟨gs, w', rfl, hl, hv⟩ := valid_rep_split e m w h.2
    exact ⟨g :: gs, w', rfl, by simp [hl], hv⟩

theorem wfL_rep (a b : List Int) : ∀ m : Nat, wfL (replicate m 0 ++ a) (replicate m 0 ++ b) = wfL a b
  | 0 => rfl
  | m + 1 => by simp only [replicate_succ, cons_append, wfL]; rw [wfL_rep a b m]; simp

/-! ## Moves and their meaning -/

def word : Nat → List Bool
  | 0 => W0 | 1 => W1 | 2 => W2 | 3 => w3 | 4 => w4 | _ => WZ

def toks (S gs : List Nat) : Toks := zipWith (fun s g => (word s, g)) S gs

theorem toks_snoc : ∀ (S gs : List Nat) (s g : Nat), S.length = gs.length →
    toks (S ++ [s]) (gs ++ [g]) = toks S gs ++ [(word s, g)]
  | [], [], s, g, _ => rfl
  | a :: S, b :: gs, s, g, h => by
    have := toks_snoc S gs s g (by simpa using h)
    simp only [toks, cons_append, zipWith_cons_cons] at *; rw [this]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem toks_rep (a : Nat) : ∀ gs : List Nat, toks (replicate gs.length a) gs = gs.map (fun g => (word a, g))
  | [] => rfl
  | g :: gs => by simp only [length_cons, replicate_succ, toks, zipWith_cons_cons, map_cons]; rw [← toks_rep a gs]; rfl

def cfgV (S v : List Nat) (rest : Toks) : Config :=
  match v with
  | [] => SC 0 rest
  | g0 :: gs => SC g0 (toks S gs ++ rest)

structure JR where
  S : List Nat
  d : List Int
  r : List Int
  n : Nat

def Sound (k : Nat) (S : List Nat) (J : JR) : Prop :=
  S.length = k ∧ J.S.length = k ∧ J.d.length = k + 1 ∧ wfL J.r J.d = true ∧
  ∀ (v : List Nat) (rest : Toks), valid v J.r = true → ReachN (cfgV S v rest) (cfgV J.S (updV v J.d) rest) J.n

def comp (a b : JR) : JR := ⟨b.S, addL a.d b.d, reqC a.r b.r a.d, a.n + b.n⟩

theorem comp_sound {k : Nat} {S : List Nat} {a b : JR} (ha : Sound k S a) (hb : Sound k a.S b) :
    Sound k S (comp a b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  obtain ⟨-, g2, g3, g4, g5⟩ := hb
  have lr : b.r.length = a.r.length := by rw [wfL_len _ _ g4, wfL_len _ _ h4, g3, h3]
  refine ⟨h1, g2, ?_, wfL_comp _ _ _ _ h4 g4 lr, ?_⟩
  · simp only [comp]; rw [addL_len _ _ (by rw [h3, g3]), h3]
  · intro v rest hv
    obtain ⟨va, vb⟩ := valid_comp v a.r b.r a.d h4 lr hv
    have := (h5 v rest va).tr (g5 _ rest vb)
    rwa [upd_comp v a.r a.d b.d va h4] at this

def lift (J : JR) (s : Nat) : JR := ⟨J.S ++ [s], J.d ++ [0], J.r ++ [0], J.n⟩

theorem cfgV_snoc (S v : List Nat) (s g : Nat) (rest : Toks) (h : S.length + 1 = v.length) :
    cfgV (S ++ [s]) (v ++ [g]) rest = cfgV S v ((word s, g) :: rest) := by
  cases v with
  | nil => simp at h
  | cons g0 gs => simp only [cons_append, cfgV]; rw [toks_snoc S gs s g (by simpa using h)]; simp

theorem lift_sound {k : Nat} {S : List Nat} {J : JR} (s : Nat) (h : Sound k S J) :
    Sound (k + 1) (S ++ [s]) (lift J s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by simp [h1], by simp [lift, h2], by simp [lift, h3], by simp only [lift]; rw [wfL_snoc]; exact h4, ?_⟩
  intro v rest hv
  have hl := valid_len _ _ hv
  rcases eq_nil_or_concat v with rfl | ⟨v', g, e⟩
  · simp [lift] at hl
  · rw [concat_eq_append] at e; subst e
    simp only [lift] at hv ⊢
    rw [valid_snoc] at hv
    have hl' := valid_len _ _ hv
    have hd : v'.length = J.d.length := by rw [hl', wfL_len _ _ h4]
    rw [updV_snoc _ _ _ hd, cfgV_snoc _ _ _ _ _ (by rw [h1, hl', wfL_len _ _ h4, h3]),
      cfgV_snoc _ _ _ _ _ (by rw [h2, updV_len _ _ hd, hd, h3])]
    exact h5 v' _ hv

def idJ : JR := ⟨[], [0], [0], 0⟩

theorem idJ_sound : Sound 0 [] idJ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro v rest hv
  match v, hv with
  | [g], _ => simp only [idJ, updV]; simpa using ReachN.refl _

/-! ## One sweep, bouncing at wall `m + 1` -/

def oneJ (m : Nat) : Nat → JR
  | 0 => ⟨replicate m 4 ++ [1], 1 :: (replicate m 0 ++ [-1]), 1 :: (replicate m 0 ++ [1]), 1⟩
  | 1 => ⟨replicate m 4 ++ [2], 1 :: (replicate m 0 ++ [0]), 1 :: (replicate m 0 ++ [0]), 1⟩
  | 2 => ⟨replicate m 4 ++ [3], 1 :: (replicate m 0 ++ [0]), 1 :: (replicate m 0 ++ [0]), 1⟩
  | 4 => match m with
    | 0 => ⟨[0], [2, -1], [1, 1], 1⟩
    | m + 1 => ⟨replicate (m + 1) 4 ++ [0], 1 :: (replicate m 0 ++ [1, -1]), 1 :: (replicate m 0 ++ [0, 1]), 1⟩
  | 5 => match m with
    | 0 => ⟨[0], [0, 0], [2, 1], 1⟩
    | m + 1 => ⟨replicate (m + 1) 4 ++ [0], 1 :: (replicate m 0 ++ [-1, 0]), 1 :: (replicate m 0 ++ [1, 1]), 1⟩
  | _ => ⟨[], [], [], 0⟩

def nxt : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0

/-- The tokens of a sample point whose first `m` walls are in state 3 and the next in state `s`. -/
theorem cfgV_low (m s g0 g : Nat) (gs : List Nat) (rest : Toks) (h : gs.length = m) (a : Nat) :
    cfgV (replicate m a ++ [s]) (g0 :: (gs ++ [g])) rest = SC g0 (gs.map (fun g => (word a, g)) ++ (word s, g) :: rest) := by
  simp only [cfgV]; rw [toks_snoc _ _ _ _ (by simp [h]), ← h, toks_rep]; simp

theorem validCons {v : List Nat} {a : Int} {r : List Int} (h : valid v (a :: r) = true) :
    ∃ g0 w, v = g0 :: w ∧ a ≤ g0 ∧ valid w r = true := by
  match v, h with
  | g0 :: w, h => simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨g0, w, rfl, h⟩

theorem valid1 {w : List Nat} {a : Int} (h : valid w [a] = true) : ∃ g, w = [g] ∧ a ≤ g := by
  obtain ⟨g, w, rfl, h1, h2⟩ := validCons h
  match w, h2 with
  | [], _ => exact ⟨g, rfl, h1⟩

theorem valid2 {w : List Nat} {a b : Int} (h : valid w [a, b] = true) : ∃ g h, w = [g, h] ∧ a ≤ g ∧ b ≤ h := by
  obtain ⟨g, w, rfl, h1, h2⟩ := validCons h
  obtain ⟨g', rfl, h3⟩ := valid1 h2
  exact ⟨g, g', rfl, h1, h3⟩

theorem oneJ_sound (m s : Nat) (hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5) :
    Sound (m + 1) (replicate m 3 ++ [s]) (oneJ m s) ∧ (oneJ m s).S = replicate m 4 ++ [nxt s] := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨by simp, by simp [oneJ], by simp [oneJ], by simp only [oneJ, wfL, wfL_rep]; decide, ?_⟩, rfl⟩
    intro v rest hv
    obtain ⟨g0, w, rfl, h0, hv⟩ := validCons hv
    obtain ⟨gs, w', rfl, hl, hw⟩ := valid_rep_split _ m w hv
    obtain ⟨g, rfl, hg⟩ := valid1 hw
    obtain ⟨x, rfl⟩ : ∃ x, g0 = x + 1 := ⟨g0 - 1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, g = y + 1 := ⟨g - 1, by omega⟩
    simp only [oneJ, updV]; rw [← hl, updV_rep]
    have e1 : ((↑(x + 1) : Int) + 1).toNat = x + 2 := by omega
    have e2 : ((↑(y + 1) : Int) + -1).toNat = y := by omega
    simp only [updV, e1, e2]
    rw [hl, cfgV_low _ _ _ _ _ _ hl, cfgV_low _ _ _ _ _ _ hl]
    exact ReachN.of1 (mv_w0 x gs y rest)
  · refine ⟨⟨by simp, by simp [oneJ], by simp [oneJ], by simp only [oneJ, wfL, wfL_rep]; decide, ?_⟩, rfl⟩
    intro v rest hv
    obtain ⟨g0, w, rfl, h0, hv⟩ := validCons hv
    obtain ⟨gs, w', rfl, hl, hw⟩ := valid_rep_split _ m w hv
    obtain ⟨g, rfl, hg⟩ := valid1 hw
    obtain ⟨x, rfl⟩ : ∃ x, g0 = x + 1 := ⟨g0 - 1, by omega⟩
    simp only [oneJ, updV]; rw [← hl, updV_rep]
    have e1 : ((↑(x + 1) : Int) + 1).toNat = x + 2 := by omega
    have e2 : ((↑g : Int) + 0).toNat = g := by omega
    simp only [updV, e1, e2]
    rw [hl, cfgV_low _ _ _ _ _ _ hl, cfgV_low _ _ _ _ _ _ hl]
    exact ReachN.of1 (mv_w1 x gs g rest)
  · refine ⟨⟨by simp, by simp [oneJ], by simp [oneJ], by simp only [oneJ, wfL, wfL_rep]; decide, ?_⟩, rfl⟩
    intro v rest hv
    obtain ⟨g0, w, rfl, h0, hv⟩ := validCons hv
    obtain ⟨gs, w', rfl, hl, hw⟩ := valid_rep_split _ m w hv
    obtain ⟨g, rfl, hg⟩ := valid1 hw
    obtain ⟨x, rfl⟩ : ∃ x, g0 = x + 1 := ⟨g0 - 1, by omega⟩
    simp only [oneJ, updV]; rw [← hl, updV_rep]
    have e1 : ((↑(x + 1) : Int) + 1).toNat = x + 2 := by omega
    have e2 : ((↑g : Int) + 0).toNat = g := by omega
    simp only [updV, e1, e2]
    rw [hl, cfgV_low _ _ _ _ _ _ hl, cfgV_low _ _ _ _ _ _ hl]
    exact ReachN.of1 (mv_w2 x gs g rest)
  · cases m with
    | zero =>
      refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, rfl⟩
      intro v rest hv
      obtain ⟨g0, g, rfl, h0, hg⟩ := valid2 hv
      obtain ⟨x, rfl⟩ : ∃ x, g0 = x + 1 := ⟨g0 - 1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, g = y + 1 := ⟨g - 1, by omega⟩
      have e1 : ((↑(x + 1) : Int) + 2).toNat = x + 3 := by omega
      have e2 : ((↑(y + 1) : Int) + -1).toNat = y := by omega
      simp only [oneJ, updV, e1, e2]
      exact ReachN.of1 (mv_w4_first x y rest)
    | succ m =>
      refine ⟨⟨by simp, by simp [oneJ], by simp [oneJ], by simp only [oneJ, wfL, wfL_rep]; decide, ?_⟩, rfl⟩
      intro v rest hv
      obtain ⟨g0, w, rfl, h0, hv⟩ := validCons hv
      obtain ⟨gs, w', rfl, hl, hw⟩ := valid_rep_split _ m w hv
      obtain ⟨h, g, rfl, hh, hg⟩ := valid2 hw
      obtain ⟨x, rfl⟩ : ∃ x, g0 = x + 1 := ⟨g0 - 1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, g = y + 1 := ⟨g - 1, by omega⟩
      simp only [oneJ, updV]; rw [← hl, updV_rep]
      have e1 : ((↑(x + 1) : Int) + 1).toNat = x + 2 := by omega
      have e2 : ((↑(y + 1) : Int) + -1).toNat = y := by omega
      have e3 : ((↑h : Int) + 1).toNat = h + 1 := by omega
      simp only [updV, e1, e2, e3]
      have c1 := cfgV_low (m + 1) 4 (x + 1) (y + 1) (gs ++ [h]) rest (by simp [hl]) 3
      have c2 := cfgV_low (m + 1) 0 (x + 2) y (gs ++ [h + 1]) rest (by simp [hl]) 4
      simp only [append_assoc, singleton_append] at c1 c2
      rw [hl, c1, c2]
      exact ReachN.of1 (mv_w4 x gs h y rest)
  · cases m with
    | zero =>
      refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, rfl⟩
      intro v rest hv
      obtain ⟨g0, g, rfl, h0, hg⟩ := valid2 hv
      obtain ⟨x, rfl⟩ : ∃ x, g0 = x + 2 := ⟨g0 - 2, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, g = y + 1 := ⟨g - 1, by omega⟩
      have e1 : ((↑(x + 2) : Int) + 0).toNat = x + 2 := by omega
      have e2 : ((↑(y + 1) : Int) + 0).toNat = y + 1 := by omega
      simp only [oneJ, updV, e1, e2]
      exact ReachN.of1 (mv_z0 x y rest)
    | succ m =>
      refine ⟨⟨by simp, by simp [oneJ], by simp [oneJ], by simp only [oneJ, wfL, wfL_rep]; decide, ?_⟩, rfl⟩
      intro v rest hv
      obtain ⟨g0, w, rfl, h0, hv⟩ := validCons hv
      obtain ⟨gs, w', rfl, hl, hw⟩ := valid_rep_split _ m w hv
      obtain ⟨h, g, rfl, hh, hg⟩ := valid2 hw
      obtain ⟨x, rfl⟩ : ∃ x, g0 = x + 1 := ⟨g0 - 1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, g = y + 1 := ⟨g - 1, by omega⟩
      obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      simp only [oneJ, updV]; rw [← hl, updV_rep]
      have e1 : ((↑(x + 1) : Int) + 1).toNat = x + 2 := by omega
      have e2 : ((↑(y + 1) : Int) + 0).toNat = y + 1 := by omega
      have e3 : ((↑(h + 1) : Int) + -1).toNat = h := by omega
      simp only [updV, e1, e2, e3]
      have c1 := cfgV_low (m + 1) 5 (x + 1) (y + 1) (gs ++ [h + 1]) rest (by simp [hl]) 3
      have c2 := cfgV_low (m + 1) 0 (x + 2) (y + 1) (gs ++ [h]) rest (by simp [hl]) 4
      simp only [append_assoc, singleton_append] at c1 c2
      rw [hl, c1, c2]
      exact ReachN.of1 (mv_z x gs h y rest)

/-! ## Whole cycles -/

/-- One sweep bouncing at wall `m + 1`, then the whole cycle `f` of the walls below it. -/
def Pj (f : JR) (m s : Nat) : JR := comp (oneJ m s) (lift f (nxt s))

theorem Pj_sound {m : Nat} {f : JR} (hf : Sound m (replicate m 4) f) (hS : f.S = replicate m 3) (s : Nat)
    (hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5) :
    Sound (m + 1) (replicate m 3 ++ [s]) (Pj f m s) ∧ (Pj f m s).S = replicate m 3 ++ [nxt s] := by
  obtain ⟨h1, h2⟩ := oneJ_sound m s hs
  refine ⟨comp_sound h1 ?_, by simp [Pj, comp, lift, hS]⟩
  rw [h2]; exact lift_sound _ hf

/-- The whole cycle of the lowest `m + 1` walls, from the cycle `f` of the lowest `m`. -/
def Fnext (f : JR) (m : Nat) : JR :=
  comp (lift f 4) (comp (Pj f m 4) (comp (Pj f m 0) (comp (Pj f m 1) (Pj f m 2))))

theorem Fnext_sound {m : Nat} {f : JR} (hf : Sound m (replicate m 4) f) (hS : f.S = replicate m 3) :
    Sound (m + 1) (replicate (m + 1) 4) (Fnext f m) ∧ (Fnext f m).S = replicate (m + 1) 3 := by
  have p4 := Pj_sound hf hS 4 (by decide)
  have p0 := Pj_sound hf hS 0 (by decide)
  have p1 := Pj_sound hf hS 1 (by decide)
  have p2 := Pj_sound hf hS 2 (by decide)
  refine ⟨?_, by simp only [Fnext, comp]; rw [p2.2]; simp [nxt, replicate_succ']⟩
  have l := lift_sound 4 hf
  simp only [Fnext]
  rw [replicate_succ']
  refine comp_sound l ?_
  rw [show (lift f 4).S = replicate m 3 ++ [4] by simp [lift, hS]]
  refine comp_sound p4.1 ?_
  rw [p4.2]
  refine comp_sound p0.1 ?_
  rw [p0.2]
  refine comp_sound p1.1 ?_
  rw [p1.2]
  exact p2.1

/-- The whole cycles of the lowest `m`, `m + 1`, …, `m + n - 1` walls. -/
def fs : Nat → Nat → JR → List (Nat × JR)
  | 0, _, _ => []
  | n + 1, m, f => (m, f) :: fs n (m + 1) (Fnext f m)

theorem fs_sound : ∀ (n m : Nat) (f : JR), Sound m (replicate m 4) f → f.S = replicate m 3 →
    ∀ e ∈ fs n m f, Sound e.1 (replicate e.1 4) e.2 ∧ e.2.S = replicate e.1 3
  | 0, _, _, _, _, e, he => by simp [fs] at he
  | n + 1, m, f, hf, hS, e, he => by
    simp only [fs, mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hf, hS⟩
    · obtain ⟨h1, h2⟩ := Fnext_sound hf hS
      exact fs_sound n (m + 1) _ h1 h2 e he

/-! ## The table of moves and one checked move -/

structure Ent where
  j : Nat
  s : Nat
  J : JR

def EntOK (e : Ent) : Prop := ∃ m, e.j = m + 1 ∧ Sound (m + 1) (replicate m 3 ++ [e.s]) e.J

/-- Row `m` of the table: the whole cycle `F m` of the lowest `m` walls, and the moves `Pj` at wall `m + 1`. -/
structure Row where
  m : Nat
  f : JR
  ps : Array Ent

def mkRow (m : Nat) (f : JR) : Row := ⟨m, f, #[0, 1, 2, 4, 5].map fun s => ⟨m + 1, s, Pj f m s⟩⟩

def RowOK (r : Row) : Prop :=
  Sound r.m (replicate r.m 4) r.f ∧ r.f.S = replicate r.m 3 ∧ ∀ e ∈ r.ps, EntOK e

def tab (K : Nat) : Array Row := (fs K 0 idJ).toArray.map fun e => mkRow e.1 e.2

theorem tab_ok (K : Nat) : ∀ r ∈ tab K, RowOK r := by
  intro r hr
  simp only [tab, Array.mem_map, List.mem_toArray] at hr
  obtain ⟨e, he, rfl⟩ := hr
  obtain ⟨hf, hS⟩ := fs_sound K 0 idJ idJ_sound rfl e he
  refine ⟨hf, hS, ?_⟩
  intro x hx
  simp only [mkRow, Array.mem_map] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 := by simpa using hs
  exact ⟨e.1, rfl, (Pj_sound hf hS s hs').1⟩

def sidx : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 4 => 3 | _ => 4

def look (T : Array Row) (j s : Nat) : Option JR :=
  match T[j - 1]? with
  | some r =>
    match r.ps[sidx s]? with
    | some e => if e.j = j ∧ e.s = s then some e.J else none
    | none => none
  | none => none

theorem look_ok (T : Array Row) (hT : ∀ r ∈ T, RowOK r) (j s : Nat) (J : JR)
    (h : look T j s = some J) : Sound j (replicate (j - 1) 3 ++ [s]) J := by
  unfold look at h
  split at h
  · rename_i r hr
    split at h
    · rename_i e he
      split at h
      · rename_i hc
        cases h
        obtain ⟨m, hm, hs⟩ := (hT r (Array.mem_of_getElem? hr)).2.2 e (Array.mem_of_getElem? he)
        obtain ⟨rfl, rfl⟩ := hc
        rw [hm]; simpa using hs
      · cases h
    · cases h
  · cases h

def decode (w : List Bool) : Option Nat :=
  if w = W0 then some 0 else if w = W1 then some 1 else if w = W2 then some 2
  else if w = w4 then some 4 else if w = WZ then some 5 else none

theorem decode_spec (w : List Bool) (s : Nat) (h : decode w = some s) : word s = w := by
  unfold decode at h
  by_cases h0 : w = W0
  · subst h0; simp at h; subst h; rfl
  simp only [h0, ↓reduceIte] at h
  by_cases h1 : w = W1
  · subst h1; simp at h; subst h; rfl
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : w = W2
  · subst h2; simp at h; subst h; rfl
  simp only [h2, ↓reduceIte] at h
  by_cases h4 : w = w4
  · subst h4; simp at h; subst h; rfl
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : w = WZ
  · subst h5; simp at h; subst h; rfl
  simp [h5] at h

/-- One checked move: the sweep that bounces at the first wall not in state 3, with the whole cycle below it. -/
def jstep (T : Array Row) (g0 : Nat) (ts : Toks) : Option (Nat × Toks × Nat) :=
  match (carried ts).2 with
  | (w, g) :: rest =>
    match decode w with
    | some s =>
      match look T ((carried ts).1.length + 1) s with
      | some J =>
        if valid (g0 :: ((carried ts).1 ++ [g])) J.r then
          match updV (g0 :: ((carried ts).1 ++ [g])) J.d with
          | g0' :: gs' => some (g0', toks J.S gs' ++ rest, J.n)
          | [] => none
        else none
      | none => none
    | none => none
  | [] => none

theorem jstep_sound (T : Array Row) (hT : ∀ r ∈ T, RowOK r) (g0 : Nat) (ts : Toks)
    (g' : Nat) (ts' : Toks) (n : Nat) (h : jstep T g0 ts = some (g', ts', n)) : ReachN (SC g0 ts) (SC g' ts') n := by
  unfold jstep at h
  split at h
  · rename_i w g rest e
    split at h
    · rename_i s hs
      split at h
      · rename_i J hJ
        split at h
        · rename_i hv
          split at h
          · rename_i g0' gs' hu
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hS := look_ok T hT _ s J hJ
            have := hS.2.2.2.2 _ rest hv
            rw [hu] at this
            have e1 : ts = (carried ts).1.map (fun g => (w3, g)) ++ (w, g) :: rest := by
              conv => lhs; rw [carried_spec ts]
              rw [e]
            have e2 := cfgV_low (carried ts).1.length s g0 g (carried ts).1 rest rfl 3
            rw [decode_spec w s hs] at e2
            simp only [Nat.add_sub_cancel] at this
            rw [e2] at this
            rw [e1]; exact this
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Whole cycles from walls in state 4 -/

/-- The leading walls in state 4 (`10010`). -/
def lead4 : Toks → List Nat × Toks
  | (w, g) :: ts => if w = w4 then ((g :: (lead4 ts).1), (lead4 ts).2) else ([], (w, g) :: ts)
  | [] => ([], [])

theorem lead4_spec : ∀ ts : Toks, ts = (lead4 ts).1.map (fun g => (w4, g)) ++ (lead4 ts).2
  | [] => rfl
  | (w, g) :: ts => by
    unfold lead4
    split
    · rename_i h; subst h; simp only [map_cons, cons_append]; rw [← lead4_spec ts]
    · rfl

/-- The whole cycle of the lowest `k` walls (all in state 4), for the largest `k ≤` the start value that fits. -/
def tryF (T : Array Row) (g0 : Nat) (gs : List Nat) (rest : Toks) : Nat → Option (Nat × Toks × Nat)
  | 0 => none
  | k + 1 =>
    match T[k + 1]? with
    | some r =>
      if r.m = k + 1 ∧ valid (g0 :: gs.take (k + 1)) r.f.r = true then
        match updV (g0 :: gs.take (k + 1)) r.f.d with
        | g0' :: gs' => some (g0', toks r.f.S gs' ++ ((gs.drop (k + 1)).map (fun g => (w4, g)) ++ rest), r.f.n)
        | [] => none
      else tryF T g0 gs rest k
    | none => tryF T g0 gs rest k

theorem tryF_sound (T : Array Row) (hT : ∀ r ∈ T, RowOK r) (g0 : Nat) (gs : List Nat) (rest : Toks) :
    ∀ (k g' : Nat) (ts' : Toks) (n : Nat), tryF T g0 gs rest k = some (g', ts', n) →
    ReachN (SC g0 (gs.map (fun g => (w4, g)) ++ rest)) (SC g' ts') n
  | 0, _, _, _, h => by simp [tryF] at h
  | k + 1, g', ts', n, h => by
    unfold tryF at h
    split at h
    · rename_i r hr
      split at h
      · rename_i hc
        obtain ⟨hm, hv⟩ := hc
        split at h
        · rename_i g0'' gs' hu
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hS, hS3, -⟩ := hT r (Array.mem_of_getElem? hr)
          rw [hm] at hS hS3
          have := hS.2.2.2.2 _ ((gs.drop (k + 1)).map (fun g => (w4, g)) ++ rest) hv
          rw [hu] at this
          have hl : (gs.take (k + 1)).length = k + 1 := by
            have := valid_len _ _ hv; rw [wfL_len _ _ hS.2.2.2.1, hS.2.2.1] at this; simpa using this
          have e1 : cfgV (replicate (k + 1) 4) (g0 :: gs.take (k + 1)) ((gs.drop (k + 1)).map (fun g => (w4, g)) ++ rest)
              = SC g0 (gs.map (fun g => (w4, g)) ++ rest) := by
            have e2 := toks_rep 4 (gs.take (k + 1))
            rw [hl] at e2
            simp only [cfgV]; rw [e2, ← append_assoc]
            show SC g0 (map (fun g => (w4, g)) (take (k + 1) gs) ++ map (fun g => (w4, g)) (drop (k + 1) gs) ++ rest) = _
            rw [← map_append, take_append_drop]
          rw [e1] at this
          exact this
        · cases h
      · exact tryF_sound T hT g0 gs rest k g' ts' n h
    · exact tryF_sound T hT g0 gs rest k g' ts' n h

def cycstep (T : Array Row) (g0 : Nat) (ts : Toks) : Option (Nat × Toks × Nat) :=
  tryF T g0 (lead4 ts).1 (lead4 ts).2 (lead4 ts).1.length

theorem cycstep_sound (T : Array Row) (hT : ∀ r ∈ T, RowOK r) (g0 : Nat) (ts : Toks) (g' : Nat) (ts' : Toks)
    (n : Nat) (h : cycstep T g0 ts = some (g', ts', n)) : ReachN (SC g0 ts) (SC g' ts') n := by
  have := tryF_sound T hT g0 _ _ _ g' ts' n h
  rwa [← lead4_spec] at this

/-! ## The checker -/

/-- One checked move: a whole cycle from walls in state 4, else a bounce with the cycle below it, else one sweep. -/
def move (T : Array Row) (g0 : Nat) (ts : Toks) : Option (Nat × Toks × Nat) :=
  match cycstep T g0 ts with
  | some r => some r
  | none =>
    match jstep T g0 ts with
    | some r => some r
    | none =>
      match step1 g0 ts with
      | some (g', ts') => some (g', ts', 1)
      | none => none

theorem move_sound (T : Array Row) (hT : ∀ r ∈ T, RowOK r) (g0 : Nat) (ts : Toks) (g' : Nat) (ts' : Toks)
    (n : Nat) (h : move T g0 ts = some (g', ts', n)) : ReachN (SC g0 ts) (SC g' ts') n := by
  unfold move at h
  split at h
  · rename_i r e; cases h; exact cycstep_sound T hT g0 ts _ _ _ e
  · split at h
    · rename_i r e; cases h; exact jstep_sound T hT g0 ts _ _ _ e
    · split at h
      · rename_i a b e
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ReachN.of1 (step1_sound g0 ts (a, b) e)
      · cases h

/-- Iterate `move` (`f` times); `N` counts a lower bound on the machine steps. -/
def drive (T : Array Row) : Nat → Nat → Toks → Nat → Option (Nat × Toks × Nat)
  | 0, g0, ts, N => some (g0, ts, N)
  | f + 1, g0, ts, N =>
    match move T g0 ts with
    | some (g', ts', n) => drive T f g' ts' (N + n)
    | none => none

theorem drive_sound (T : Array Row) (hT : ∀ r ∈ T, RowOK r) :
    ∀ (f g0 : Nat) (ts : Toks) (N : Nat) (g' : Nat) (ts' : Toks) (N' : Nat),
    ReachN init (SC g0 ts) N → drive T f g0 ts N = some (g', ts', N') → ReachN init (SC g' ts') N'
  | 0, g0, ts, N, g', ts', N', h0, h => by
    simp only [drive, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact h0
  | f + 1, g0, ts, N, g', ts', N', h0, h => by
    unfold drive at h
    split at h
    · rename_i a b n e
      exact drive_sound T hT f _ _ _ _ _ _ (h0.tr (move_sound T hT g0 ts _ _ _ e)) h
    · cases h

end H144992

#print axioms H144992.drive_sound
