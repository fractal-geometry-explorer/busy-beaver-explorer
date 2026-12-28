import SymRuns
import WindowLaps
import Machine
import Lap

/-!
# A fast program for the blank-tape run, and its proof

The tape when F stands at the left end of a window of pairs (`C`): items `X` (runs) on the left, the window's bits `T` on the right.

* `lap1`: one lap, run through; the window may end up longer or shorter.
* `jump`: 2, 4 or 8 laps on the left part are compared, a family of tapes `Y i j` with run lengths `a + b·i + c·j` is guessed from them,
  and checked for all i and j at once: the laps lead from `Y i (j+1)` to `Y (i+1) j`, whatever the window holds (`turns_spec`).  With the number
  of laps N that the carry stays in the window (`WindowLaps.lean`), all of them are taken in one jump (`cycles`, `jump_spec`), with the exact
  number of steps.
* `check goal n0 fuel laps` runs from blank tape until `goal` steps are made; `check_spec`: if it says so, the machine does not halt in the
  first `goal` steps.

Where the window ends and when a jump is tried is a free choice, so nothing has to be proved about it.
-/

namespace H147101
open TM TM.Sym

def cellsR (T : List Bool) : List Bool := true :: (T.reverse.flatMap fun v => [v, true]) ++ [true]

def strip (l : List Bool) : List Bool := (l.reverse.dropWhile (! ·)).reverse

def pairs? : List Bool → Option (List Bool)
  | [] => some []
  | [_] => none
  | v :: true :: l => (pairs? l).map (v :: ·)
  | _ :: false :: _ => none

/-- the bits of a right side `1 (v 1)* 1`, from the right end -/
def parseR (l : List Bool) : Option (List Bool) :=
  match strip l with
  | true :: l => match l.reverse with
    | true :: l' => (pairs? l'.reverse).map List.reverse
    | _ => none
  | _ => none

def flatLit : Items → Option (List Bool)
  | [] => some []
  | (w, k) :: s => if k.isLit then (flatLit s).map (w ++ ·) else none

def one1 (m : Nat) (c : ECfg St) : Option (List Bool) :=
  if c.q = .F ∧ c.rr.head? = some true then
    match flatLit c.r with
    | none => none
    | some r => let l := strip (c.rr ++ r)
      if l.length = 2 * m + 2 then parseR l else none
  else none

/-- run a closed tape until F stands `m` pairs from the right end -/
def toF (m n0 : Nat) : Nat → ECfg St → Option (ECfg St × List Bool)
  | 0, _ => none
  | f + 1, c => match emove trans false c with
    | none => none
    | some c => match (if c.n.a ≤ n0 then none else one1 m c) with
      | some T => some (c, T)
      | none => toF m n0 f c

structure Lc where
  X : Items
  T : List Bool
  n : Nat

/-- write out copies of a run so that at least `c` cells next to the head are literal -/
def expose (c : Nat) : Items → Items
  | [] => []
  | (w, k) :: s =>
    if k.isLit then (w, k) :: expose (c - w.length) s
    else
      let j := min k.a (c / w.length + 1)
      if c = 0 then (w, k) :: s
      else ((List.replicate j w).flatten, .one) :: consRun w ⟨k.a - j, k.b, k.c⟩ (expose (c - j * w.length) s)

def lap1 (m fuel : Nat) (s : Lc) : Option Lc :=
  match toF m s.n fuel ⟨expose (2 * (m - s.T.length)) s.X, [], cellsR s.T, [], .F, ⟨s.n, 0, 0⟩⟩ with
  | none => none
  | some (c, T) => some ⟨canon (litOf c.ll c.l), T, c.n.a⟩

def turn (X : Items) (n : Aff) : Option (Items × Aff) :=
  match toEdge trans 5000 ⟨X, [], [true], [], .F, n⟩ with
  | some c => if c.q = .D then some (canon (litOf c.ll c.l), c.n) else none
  | none => none

def turns : Nat → Items → Aff → Option (Items × Aff)
  | 0, X, n => some (X, n)
  | p + 1, X, n => match turn X n with
    | none => none
    | some (Y, n) => turns p Y n

/-- guess a family from `X0`, `X1`, `X2` (one and two cycles later) and the number of cycles it lasts -/
def guess : Items → Items → Items → Option (Nat × List (Nat × Nat))   -- bound, list of (up, down)
  | [], [], [] => some (10 ^ 60, [])
  | (w, k) :: A, (w1, k1) :: B, (w2, k2) :: C =>
    if w = w1 ∧ w1 = w2 then
      match guess A B C with
      | none => none
      | some (N, ds) =>
        if k.a ≤ k1.a then if k1.a + (k1.a - k.a) = k2.a then some (N, (k1.a - k.a, 0) :: ds) else none
        else if k2.a + (k.a - k1.a) = k1.a ∧ 60 < k.a then
          some (min N ((k.a - 60) / (k.a - k1.a)), (0, k.a - k1.a) :: ds)
        else none
    else none
  | _, _, _ => none

def family (N : Nat) : Items → List (Nat × Nat) → Items
  | (w, k) :: X, (u, d) :: ds => (w, ⟨k.a - d * N, u, d⟩) :: family N X ds
  | _, _ => []

def shiftJ (X : Items) : Items := X.map fun x => (x.1, ⟨x.2.a + x.2.c, x.2.b, x.2.c⟩)
def shiftI (X : Items) : Items := X.map fun x => (x.1, ⟨x.2.a + x.2.b, x.2.b, x.2.c⟩)
def atEnd (N : Nat) (X : Items) : Items := X.map fun x => (x.1, ⟨x.2.a + x.2.b * N, 0, 0⟩)
def atStart (N : Nat) (X : Items) : Items := X.map fun x => (x.1, ⟨x.2.a + x.2.c * N, 0, 0⟩)

/-- the number of cycles before the carry leaves the window, at most `N0` -/
def pick (p N0 : Nat) : Res → Nat
  | .ex e => e.d / p
  | .stay _ => N0
  | .bad => 0

def jump (p : Nat) (s : Lc) (m : Memo) : Option Lc × Memo :=
  match turns p s.X ⟨0, 0, 0⟩ with
  | none => (none, m)
  | some (X1, _) => match turns p X1 ⟨0, 0, 0⟩ with
    | none => (none, m)
    | some (X2, _) => match guess s.X X1 X2 with
      | none => (none, m)
      | some (N0, ds) =>
        let P := chunks 10000 s.T []
        let (r, m) := G P (p * N0) m
        let N := pick p N0 r
        if N < 4 then (none, m) else
        match G P (p * N) m with
        | (.stay q, m) =>
          let Y := family N s.X ds
          match turns p (shiftJ Y) ⟨0, 0, 0⟩ with
          | some (Z, n) =>
            if Z = shiftI Y ∧ atStart N Y = s.X then
              (some ⟨atEnd N Y, flat q, s.n + (n.a * N + (n.b + n.c) * (N * (N - 1) / 2))⟩, m)
            else (none, m)
          | none => (none, m)
        | (_, m) => (none, m)

def jumps (s : Lc) (m : Memo) : Option Lc × Memo :=
  match jump 2 s m with
  | (some s, m) => (some s, m)
  | (none, m) => match jump 4 s m with
    | (some s, m) => (some s, m)
    | (none, m) => jump 8 s m

/-! ## Turns, cycles and jumps are the machine's own steps -/

/-! one lap on the bits is one lap of the machine -/

theorem tr_inc : ∀ (W U : List Bool), tr .f W = (U, .k) → inc (W.map (!·)) = some U
  | [], U, h => by simp [tr] at h
  | false :: W, U, h => by
    simp only [tr, Prod.mk.injEq, Bool.false_eq_true, ite_false] at h
    have := tr_inc W _ (Prod.ext rfl h.2)
    simp only [List.map_cons, Bool.not_false, inc, this, Option.map_some, ← h.1]
  | [true], U, h => by simp [tr] at h
  | true :: false :: W, U, h => by
    simp only [tr, Prod.mk.injEq, ite_true, Bool.false_eq_true, ite_false, tr_k, and_true] at h
    simp only [List.map_cons, Bool.not_true, Bool.not_false, inc, ← h]
  | true :: true :: W, U, h => by
    simp only [tr, Prod.mk.injEq, ite_true] at h
    have := tr_inc W _ (Prod.ext rfl h.2)
    simp only [List.map_cons, Bool.not_true, inc, this, Option.map_some, ← h.1]

/-- the window at the right end, its bits listed from the right end -/
def win (W : List Bool) : Tape := encD W.reverse (cons true blank)

/-- F at the left end of the window `W`, with the items `X` to its left -/
def C (i j : Nat) (X : Items) (W : List Bool) : Config := ⟨dn i j X blank, cons true (win W), .F⟩

theorem win_lap {W U : List Bool} (h : tr .f W = (U, .k)) (L : Tape) :
    ReachGe trans ⟨L, win W, .D⟩ ⟨L, cons true (win U), .F⟩ 0 := by
  have h1 := tr_inc W U h
  have e : (W.reverse.map (!·)).reverse = W.map (!·) := by rw [List.map_reverse, List.reverse_reverse]
  obtain ⟨n, hn⟩ := lap W.reverse U (by rw [e]; exact h1) L blank
  rw [cons_false_blank, cons_false_blank] at hn
  exact ⟨n, Nat.zero_le _, hn⟩

theorem turn_spec {X Y : Items} {n n' : Aff} (h : turn X n = some (Y, n')) (i j : Nat) {W U : List Bool}
    (hW : tr .f W = (U, .k)) :
    ∃ m, n'.ev i j = n.ev i j + m ∧ ReachGe trans (C i j X W) (C i j Y U) m := by
  unfold turn at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨⟨m, h1, h2⟩, h3, h4⟩ := toEdge_spec (i := i) (j := j) (R := win W) _ hc
      refine ⟨m, h1, ?_⟩
      have := (ReachGe.of_steps trans h2).trans trans (c₃ := C i j (canon (litOf c.ll c.l)) U) (b := 0) (by
        have := win_lap hW (app c.ll (dn i j c.l blank))
        simp only [ECfg.cfg, h3, h4, hq, app_nil, dn_nil, C, dn_canon, dn_litOf]
        exact this)
      exact this
    · cases h
  · cases h

theorem turns_spec (i j : Nat) : ∀ (p : Nat) {X Y : Items} {n n' : Aff}, turns p X n = some (Y, n') → ∀ {W U : List Bool},
    laps p W = some U → ∃ m, n'.ev i j = n.ev i j + m ∧ ReachGe trans (C i j X W) (C i j Y U) m
  | 0, X, Y, n, n', h, W, U, hW => by
    simp only [turns, Option.some.injEq, Prod.mk.injEq] at h
    simp only [laps, Option.some.injEq] at hW
    obtain ⟨rfl, rfl⟩ := h; subst hW
    exact ⟨0, rfl, ReachGe.refl _ _⟩
  | p + 1, X, Y, n, n', h, W, U, hW => by
    unfold turns at h
    split at h
    · cases h
    · rename_i Z n1 h1
      simp only [laps] at hW
      split at hW
      · rename_i V hV
        obtain ⟨m, e1, r1⟩ := turn_spec h1 i j hV
        obtain ⟨m', e2, r2⟩ := turns_spec i j p h hW
        exact ⟨m + m', by omega, r1.trans trans r2⟩
      · cases hW

theorem dn_shiftJ (i j : Nat) (X : Items) (B : Tape) : dn i j (shiftJ X) B = dn i (j + 1) X B := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    show rep _ _ (dn i j (shiftJ X) B) = rep _ _ _
    rw [ih]; congr 1 <;> (simp only [Aff.ev, Nat.mul_add]; try omega)

theorem dn_shiftI (i j : Nat) (X : Items) (B : Tape) : dn i j (shiftI X) B = dn (i + 1) j X B := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    show rep _ _ (dn i j (shiftI X) B) = rep _ _ _
    rw [ih]; congr 1 <;> (simp only [Aff.ev, Nat.mul_add]; try omega)

theorem dn_atEnd (N : Nat) (X : Items) (B : Tape) : dn 0 0 (atEnd N X) B = dn N 0 X B := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    show rep _ _ (dn 0 0 (atEnd N X) B) = rep _ _ _
    rw [ih]; congr 1 <;> (simp only [Aff.ev]; try omega)

theorem dn_atStart (N : Nat) (X : Items) (B : Tape) : dn 0 0 (atStart N X) B = dn 0 N X B := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    show rep _ _ (dn 0 0 (atStart N X) B) = rep _ _ _
    rw [ih]; congr 1 <;> (simp only [Aff.ev]; try omega)

def tri (k : Nat) : Nat := k * (k - 1) / 2

theorem tri_succ (k : Nat) : tri (k + 1) = tri k + k := by
  unfold tri
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, ← Nat.add_mul]
    rw [this, Nat.add_mul_div_left _ _ (by decide)]

/-- **`N` cycles at once.**  `p` turns take the family from (i, j + 1) to (i + 1, j), whatever `i` and `j` are. -/
theorem cycles {p : Nat} {Y : Items} {n : Aff} (h : turns p (shiftJ Y) ⟨0, 0, 0⟩ = some (shiftI Y, n)) (N : Nat) {W : List Bool} :
    ∀ (M j : Nat) {U : List Bool}, M + j = N → laps (p * M) W = some U →
      ∃ m, m + n.c * tri j = n.a * M + n.b * tri M + n.c * tri N ∧ ReachGe trans (C 0 N Y W) (C M j Y U) m
  | 0, j, U, hj, hU => by
    simp only [Nat.mul_zero, laps, Option.some.injEq] at hU
    subst hU
    have : j = N := by omega
    subst this
    exact ⟨0, by simp [tri], ReachGe.refl _ _⟩
  | M + 1, j, U, hj, hU => by
    rw [Nat.mul_succ, laps_add] at hU
    obtain ⟨V, hV, hU⟩ := Option.bind_eq_some_iff.mp hU
    obtain ⟨m, e, r⟩ := cycles h N M (j + 1) (by omega) hV
    obtain ⟨m', e', r'⟩ := turns_spec M j p h hU
    refine ⟨m + m', ?_, r.trans trans ?_⟩
    · simp only [Aff.ev] at e'
      rw [tri_succ] at e ⊢
      simp only [Nat.mul_add, Nat.mul_one] at e ⊢
      omega
    · simpa only [C, dn_shiftJ, dn_shiftI] using r'

theorem jump_spec {p : Nat} {s : Lc} {m : Memo} (hm : MemoOK m) :
    MemoOK (jump p s m).2 ∧ ∀ s', (jump p s m).1 = some s' →
      ∃ k, s'.n = s.n + k ∧ ReachGe trans (C 0 0 s.X s.T) (C 0 0 s'.X s'.T) k := by
  unfold jump
  split
  · exact ⟨hm, by simp⟩
  split
  · exact ⟨hm, by simp⟩
  split
  · exact ⟨hm, by simp⟩
  rename_i N0 ds _
  dsimp only
  have hP : flat (chunks 10000 s.T []) = s.T := by rw [chunks_spec]; rfl
  generalize chunks 10000 s.T [] = P at hP
  have g1 := (G_spec _ P rfl (p * N0) m hm).2
  generalize G P (p * N0) m = r1 at g1
  obtain ⟨r, m1⟩ := r1
  dsimp only at g1 ⊢
  generalize pick p N0 r = N
  split
  · exact ⟨g1, by simp⟩
  have g2 := G_spec _ P rfl (p * N) m1 g1
  generalize family N s.X ds = Y
  split
  · rename_i q m2 hg
    rw [hg] at g2
    obtain ⟨g2, g3⟩ := g2
    split
    · rename_i Z n ht
      split
      · rename_i hc
        obtain ⟨hZ, hs⟩ := hc
        refine ⟨g3, ?_⟩
        intro s' hs'
        simp only [Option.some.injEq] at hs'
        subst hs'
        subst hZ
        have hl : laps (p * N) s.T = some (flat q) := by rw [← hP]; exact g2
        obtain ⟨k, e, r⟩ := cycles ht N N 0 rfl hl
        refine ⟨k, ?_, ?_⟩
        · have : tri 0 = 0 := rfl
          rw [this] at e
          simp only [Nat.add_mul]
          show _ = _
          simp only [tri] at e
          omega
        · rw [← hs]
          simpa only [C, dn_atEnd, dn_atStart] using r
      · exact ⟨g3, by simp⟩
    · exact ⟨g3, by simp⟩
  · rename_i r' m2 _ hg
    rw [hg] at g2
    exact ⟨g2.2, by simp⟩

theorem jumps_spec {s : Lc} {m : Memo} (hm : MemoOK m) :
    MemoOK (jumps s m).2 ∧ ∀ s', (jumps s m).1 = some s' →
      ∃ k, s'.n = s.n + k ∧ ReachGe trans (C 0 0 s.X s.T) (C 0 0 s'.X s'.T) k := by
  unfold jumps
  have h2 := jump_spec (p := 2) (s := s) hm
  split
  · rename_i s1 m1 h; rw [h] at h2; exact h2
  · rename_i m1 h; rw [h] at h2
    have h4 := jump_spec (p := 4) (s := s) h2.1
    split
    · rename_i s1 m1 h; rw [h] at h4; exact h4
    · rename_i m1 h; rw [h] at h4
      exact jump_spec (p := 8) (s := s) h4.1

/-! ## concrete laps -/

theorem strip_spec (l : List Bool) : app (strip l) blank = app l blank := by
  have : ∀ r : List Bool, app (r.dropWhile (! ·)).reverse blank = app r.reverse blank := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih =>
      cases b
      · rw [List.dropWhile_cons_of_pos (by rfl), ih, List.reverse_cons, ← app_app]
        congr 1
        exact cons_false_blank.symm
      · rw [List.dropWhile_cons_of_neg (by simp)]
  have h := this l.reverse
  rwa [List.reverse_reverse] at h

theorem pairs_spec : ∀ (l vs : List Bool), pairs? l = some vs → ∀ R : Tape, app l R = encD vs R
  | [], vs, h, R => by simp only [pairs?, Option.some.injEq] at h; subst h; rfl
  | [_], vs, h, R => by simp [pairs?] at h
  | v :: true :: l, vs, h, R => by
    simp only [pairs?, Option.map_eq_some_iff] at h
    obtain ⟨us, h1, rfl⟩ := h
    simp only [app_cons, encD, pairs_spec l us h1 R]
  | _ :: false :: _, vs, h, R => by simp [pairs?] at h

theorem parseR_spec {l T : List Bool} (h : parseR l = some T) : app l blank = cons true (win T) := by
  unfold parseR at h
  split at h
  · rename_i l1 h1
    split at h
    · rename_i l2 h2
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨vs, h3, rfl⟩ := h
      rw [← strip_spec, h1, app_cons]
      congr 1
      have : l1 = l2.reverse ++ [true] := by rw [← List.reverse_reverse l1, h2, List.reverse_cons]
      rw [this, ← app_app, pairs_spec _ _ h3, win, List.reverse_reverse]
      rfl
    · cases h
  · cases h

theorem cellsR_spec (T : List Bool) : app (cellsR T) blank = cons true (win T) := by
  unfold cellsR win
  rw [List.cons_append, app_cons, ← app_app]
  congr 1
  show app _ (cons true blank) = _
  generalize T.reverse = vs
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.flatMap_cons, ← app_app, ih]; rfl

theorem flatLit_spec : ∀ (s : Items) (l : List Bool), flatLit s = some l → dn 0 0 s blank = app l blank
  | [], l, h => by simp only [flatLit, Option.some.injEq] at h; subst h; rfl
  | (w, k) :: s, l, h => by
    unfold flatLit at h
    split at h
    · rename_i hk
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r, h1, rfl⟩ := h
      rw [dn_cons, Aff.isLit_ev 0 0 hk, rep_one, flatLit_spec s r h1, app_app]
    · cases h

theorem one1_spec {m : Nat} {c : ECfg St} {T : List Bool} (h : one1 m c = some T) :
    c.cfg 0 0 blank = C 0 0 (canon (litOf c.ll c.l)) T := by
  unfold one1 at h
  split at h
  · rename_i hq
    split at h
    · cases h
    · rename_i r hr
      dsimp only at h
      split at h
      · have := parseR_spec h
        rw [strip_spec, ← app_app, ← flatLit_spec _ _ hr] at this
        simp only [ECfg.cfg, C, dn_canon, dn_litOf, this, hq.1]
      · cases h
  · cases h

theorem toF_spec {m n0 : Nat} : ∀ (f : Nat) {c c' : ECfg St} {T : List Bool}, toF m n0 f c = some (c', T) →
    Goes 0 0 trans blank c c' ∧ c'.cfg 0 0 blank = C 0 0 (canon (litOf c'.ll c'.l)) T
  | 0, _, _, _, h => by cases h
  | f + 1, c, c', T, h => by
    unfold toF at h
    split at h
    · cases h
    · rename_i c1 h1
      have g := emove_spec (i := 0) (j := 0) h1 (R := blank) (fun _ => rfl)
      split at h
      · rename_i T' h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        split at h2
        · cases h2
        · exact ⟨g, one1_spec h2⟩
      · obtain ⟨g2, h3⟩ := toF_spec f h
        exact ⟨g.trans g2, h3⟩

theorem dn_expose (i j : Nat) : ∀ (X : Items) (c : Nat) (B : Tape), dn i j (expose c X) B = dn i j X B
  | [], c, B => rfl
  | (w, k) :: s, c, B => by
    unfold expose
    split
    · simp only [dn_cons, dn_expose i j s]
    · dsimp only
      split
      · rfl
      · generalize hq : min k.a (c / w.length + 1) = q
        have hq' : q ≤ k.a := by omega
        rw [dn_cons, dn_consRun, dn_expose i j s, dn_cons, Aff.ev_one, rep_one]
        have e : k.ev i j = q + (⟨k.a - q, k.b, k.c⟩ : Aff).ev i j := by simp only [Aff.ev]; omega
        rw [e, rep_add]
        clear hq hq' e
        generalize rep _ w (dn i j s B) = B'
        induction q with
        | zero => rfl
        | succ q ih => rw [List.replicate_succ, List.flatten_cons, ← app_app, ih]; rfl

theorem lap1_spec {m fuel : Nat} {s s' : Lc} (h : lap1 m fuel s = some s') :
    ∃ k, s'.n = s.n + k ∧ ReachGe trans (C 0 0 s.X s.T) (C 0 0 s'.X s'.T) k := by
  unfold lap1 at h
  split at h
  · cases h
  · rename_i c T hc
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨⟨k, e, r⟩, h2⟩ := toF_spec _ hc
    refine ⟨k, by simpa [Aff.ev] using e, ?_⟩
    rw [h2] at r
    have h3 : C 0 0 s.X s.T = (⟨expose (2 * (m - s.T.length)) s.X, [], cellsR s.T, [], .F, ⟨s.n, 0, 0⟩⟩ : ECfg St).cfg 0 0 blank := by
      simp only [ECfg.cfg, C, dn_expose, dn_nil, cellsR_spec, app_nil]
    rw [h3]
    exact ReachGe.of_steps trans r

/-! ## The whole program -/

structure Ctl where
  target : Nat      -- length of the window wanted at the end of the next lap
  hold : Nat        -- laps before the window may be made longer again

/-- the next concrete lap, with the window lengthened over what an event left behind -/
def stepLap (s : Lc) (t : Ctl) : Lc × Ctl :=
  let tg := match s.X with
    | (w, k) :: _ :: _ => if t.hold = 0 ∧ k.isLit then s.T.length + w.length / 2 + 60 else t.target
    | _ => t.target
  let hold := if tg = t.target then t.hold else 200
  match lap1 tg 20000 s with
  | some s' => (s', ⟨tg, hold - 1⟩)
  | none => (s, ⟨tg - 8, 20⟩)

/-- laps and jumps until `goal` steps are made; the result says if that happened -/
def go (goal : Nat) : Nat → Lc → Ctl → Memo → Bool
  | 0, s, _, _ => decide (goal ≤ s.n)
  | f + 1, s, t, m =>
    if goal ≤ s.n then true else
    match (if f % 2 = 0 then jumps s m else (none, m)) with
    | (some s, m) => go goal f s t m
    | (none, m) => let r := stepLap s t; go goal f r.1 r.2 m

/-- the blank-tape run up to the first place at least `n0` steps on where F stands `m` pairs from the right end -/
def start (m n0 : Nat) : Nat → ECfg St → Option Lc
  | 0, _ => none
  | f + 1, c => match emove trans false c with
    | none => none
    | some c => match (if c.n.a ≤ n0 then none else one1 m c) with
      | some T => some ⟨canon (litOf c.ll c.l), T, c.n.a⟩
      | none => start m n0 f c

def check (goal n0 fuel laps : Nat) : Bool :=
  match start 100 n0 fuel ⟨[], [], [], [], .A, ⟨0, 0, 0⟩⟩ with
  | some s => go goal laps s ⟨100, 0⟩ ∅
  | none => false

theorem stepLap_spec (s : Lc) (t : Ctl) :
    ∃ k, (stepLap s t).1.n = s.n + k ∧ ReachGe trans (C 0 0 s.X s.T) (C 0 0 (stepLap s t).1.X (stepLap s t).1.T) k := by
  unfold stepLap
  dsimp only
  split
  · rename_i s' h; exact lap1_spec h
  · exact ⟨0, rfl, ReachGe.refl _ _⟩

def At (s : Lc) : Prop := ReachGe trans (blankCfg .A) (C 0 0 s.X s.T) s.n

theorem At.next {s s' : Lc} (h : At s) (h' : ∃ k, s'.n = s.n + k ∧ ReachGe trans (C 0 0 s.X s.T) (C 0 0 s'.X s'.T) k) : At s' := by
  obtain ⟨k, e, r⟩ := h'
  unfold At
  rw [e]
  exact h.trans trans r

theorem go_spec {goal : Nat} : ∀ (f : Nat) (s : Lc) (t : Ctl) (m : Memo), At s → MemoOK m → go goal f s t m = true →
    ∃ c, steps goal (blankCfg .A) = some c
  | 0, s, _, _, hs, _, h => (ReachGe.mono trans hs (by simpa [go] using h)).runs trans
  | f + 1, s, t, m, hs, hm, h => by
    unfold go at h
    split at h
    · rename_i hg; exact (ReachGe.mono trans hs hg).runs trans
    · have hj : MemoOK (if f % 2 = 0 then jumps s m else (none, m)).2 ∧
          ∀ s', (if f % 2 = 0 then jumps s m else (none, m)).1 = some s' →
            ∃ k, s'.n = s.n + k ∧ ReachGe trans (C 0 0 s.X s.T) (C 0 0 s'.X s'.T) k := by
        split
        · exact jumps_spec hm
        · exact ⟨hm, by simp⟩
      split at h
      · rename_i s' m' e
        rw [e] at hj
        exact go_spec f _ _ _ (hs.next (hj.2 _ rfl)) hj.1 h
      · rename_i m' e
        rw [e] at hj
        exact go_spec f _ _ _ (hs.next (stepLap_spec s t)) hj.1 h

theorem start_spec {m n0 : Nat} : ∀ (f : Nat) (c : ECfg St) (s : Lc),
    ReachGe trans (blankCfg .A) (c.cfg 0 0 blank) c.n.a → start m n0 f c = some s → At s
  | 0, _, _, _, h => by cases h
  | f + 1, c, s, hc, h => by
    unfold start at h
    split at h
    · cases h
    · rename_i c1 h1
      obtain ⟨k, e, r⟩ := emove_spec (i := 0) (j := 0) h1 (R := blank) (fun _ => rfl)
      have hc1 : ReachGe trans (blankCfg .A) (c1.cfg 0 0 blank) c1.n.a := by
        have : c1.n.a = c.n.a + k := by simpa [Aff.ev] using e
        rw [this]; exact hc.trans trans (ReachGe.of_steps trans r)
      split at h
      · rename_i T h2
        simp only [Option.some.injEq] at h
        subst h
        split at h2
        · cases h2
        · rw [one1_spec h2] at hc1; exact hc1
      · exact start_spec f c1 s hc1 h

/-- If the program says so, the machine makes `goal` steps from blank tape without a halt. -/
theorem check_spec {goal n0 fuel laps : Nat} (h : check goal n0 fuel laps = true) : ∃ c, steps goal (blankCfg .A) = some c := by
  unfold check at h
  split at h
  · rename_i s hs
    exact go_spec _ _ _ _ (start_spec _ _ _ (ReachGe.refl _ _) hs) MemoOK.empty h
  · cases h

end H147101
