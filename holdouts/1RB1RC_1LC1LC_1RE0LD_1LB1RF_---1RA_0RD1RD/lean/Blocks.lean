import Sizes

/-!
# Whole blocks of rounds from the leading digits

A `Seg` is what a word of formal moves (Sizes.lean) does: the affine map on the pair, the number of moves and the
rows of subtractions in it.  `Is` ties it to a word, `Seg.comp` joins two, and `PSeg` carries the proof along, so the
search `look` below is free to guess: it reads the leading digits of the two counts, finds the moves they force and
multiplies the blocks together in a balanced way (the method of the fast Euclidean algorithm).  Only `jump` matters
for truth: it applies a block to the exact counts and accepts it when the end is large enough for `follow`.
-/

namespace H151747

/-- `(u, v) ↦ (a u + b v + e, c u + d v + f)`, `n` moves, ending in family `j`; `pre`, `suf`, `mx`: the rows of
subtractions at the start, at the end, and the longest; `all`: no turn at all. -/
structure Seg where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  n : Nat
  j : K
  pre : Nat
  suf : Nat
  mx : Nat
  all : Bool

structure Is (j : K) (s : Seg) (w : List Bool) : Prop where
  len : w.length = s.n
  map : ∀ u v, run w (j, u, v) = (s.j, s.a * u + s.b * v + s.e, s.c * u + s.d * v + s.f)
  fin : ∀ k, fin k w ≤ if s.all then k + s.suf else s.suf
  mxr : ∀ k, mxr k w ≤ max (k + s.pre) s.mx

/-- `s` first, then `t`. -/
def Seg.comp (s t : Seg) : Seg where
  a := t.a * s.a + t.b * s.c
  b := t.a * s.b + t.b * s.d
  c := t.c * s.a + t.d * s.c
  d := t.c * s.b + t.d * s.d
  e := t.a * s.e + t.b * s.f + t.e
  f := t.c * s.e + t.d * s.f + t.f
  n := s.n + t.n
  j := t.j
  pre := if s.all then max s.pre (s.suf + t.pre) else s.pre
  suf := if t.all then s.suf + t.suf else t.suf
  mx := max (max s.mx t.mx) (if s.all then 0 else s.suf + t.pre)
  all := s.all && t.all

theorem Is.comp {j : K} {s t : Seg} {w w' : List Bool} (h : Is j s w) (h' : Is s.j t w') :
    Is j (s.comp t) (w ++ w') where
  len := by simp only [List.length_append, h.len, h'.len, Seg.comp]
  map u v := by
    rw [run_append, h.map, h'.map]
    simp only [Seg.comp, Prod.mk.injEq, true_and]
    constructor <;> grind
  fin k := by
    have h1 := h.fin k
    have h2 := h'.fin (H151747.fin k w)
    rw [fin_append]
    simp only [Seg.comp]
    rcases Bool.eq_false_or_eq_true s.all with p | p <;> rcases Bool.eq_false_or_eq_true t.all with q | q <;>
      simp only [p, q, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
  mxr k := by
    have h1 := h.fin k
    have h2 := h'.mxr (H151747.fin k w)
    have h3 := h.mxr k
    rw [mxr_append]
    simp only [Seg.comp]
    rcases Bool.eq_false_or_eq_true s.all with p | p <;> simp only [p, Bool.false_eq_true, ite_true, ite_false] at * <;> omega

/-- The block of no moves, and the two single moves. -/
def Seg.one (j : K) : Seg := ⟨1, 0, 0, 1, 0, 0, 0, j, 0, 0, 0, true⟩
def Seg.sub : K → Seg
  | .p => ⟨3, 0, -1, 1, 2, -1, 1, .p, 1, 1, 0, true⟩
  | .q => ⟨3, 0, -1, 1, 3, -1, 1, .q, 1, 1, 0, true⟩
def Seg.turn : K → Seg
  | .p => ⟨0, 3, 1, -1, 3, -2, 1, .q, 0, 0, 0, false⟩
  | .q => ⟨0, 3, 1, -1, 5, -2, 1, .p, 0, 0, 0, false⟩

theorem is_one (j : K) : Is j (Seg.one j) [] :=
  ⟨rfl, fun u v => by simp [run, Seg.one], fun k => by simp [H151747.fin, Seg.one],
    fun k => by simp [H151747.mxr, Seg.one]⟩

theorem is_sub (j : K) : Is j (Seg.sub j) [true] := by
  cases j <;> exact ⟨rfl, fun u v => by simp only [run, mv, Seg.sub, Prod.mk.injEq, true_and]; omega,
    fun k => by simp [H151747.fin, Seg.sub], fun k => by simp [H151747.mxr, Seg.sub]⟩

theorem is_turn (j : K) : Is j (Seg.turn j) [false] := by
  cases j <;> exact ⟨rfl, fun u v => by simp only [run, mv, Seg.turn, Prod.mk.injEq, true_and]; omega,
    fun k => by simp [H151747.fin, Seg.turn], fun k => by simp [H151747.mxr, Seg.turn]⟩

/-- A block together with the proof that some word does it. -/
def PSeg (j : K) := { s : Seg // ∃ w, Is j s w }

def PSeg.one (j : K) : PSeg j := ⟨Seg.one j, _, is_one j⟩

@[inline] def PSeg.comp {j : K} (s : PSeg j) (t : PSeg s.1.j) : PSeg j :=
  ⟨s.1.comp t.1, let ⟨_, h⟩ := s.2; let ⟨_, h'⟩ := t.2; ⟨_, h.comp h'⟩⟩

/-! ## The search (nothing here needs to be right) -/

/-- Rounds from two short numbers `u, v`, as long as the digits below them cannot change the next move. -/
def short {j : K} : Nat → Int → Int → PSeg j → PSeg j
  | 0, _, _, s => s
  | fuel + 1, u, v, s =>
    let er : Int := 2 * (s.1.a.natAbs + s.1.b.natAbs + s.1.c.natAbs + s.1.d.natAbs) + 20
    let df := u - v
    if df < er ∧ -er < df then s
    else if df < 0 then short fuel (3 * u + 2) (v - u - 1) (s.comp ⟨_, _, is_sub _⟩)
    else short fuel (3 * v + 3) (u - v - 2) (s.comp ⟨_, _, is_turn _⟩)

@[inline] def bits (x : Int) : Nat := x.natAbs.log2

/-- The block forced by the leading digits of `u, v`: half of the digits first, then again on the result. -/
def look : Nat → (j : K) → Int → Int → PSeg j
  | 0, j, _, _ => PSeg.one j
  | fuel + 1, j, u, v =>
    let n := max (bits u) (bits v)
    if n ≤ 28 then short 60 u v (PSeg.one j)
    else
      let k := n / 2
      let s := look fuel j (u >>> k) (v >>> k)
      if s.1.n = 0 then s
      else
        let x := s.1.a * u + s.1.b * v + s.1.e
        let y := s.1.c * u + s.1.d * v + s.1.f
        let er := max (max (max (bits s.1.a) (bits s.1.b)) (max (bits s.1.c) (bits s.1.d))) (max (bits s.1.e) (bits s.1.f)) + 3
        if max (bits x) (bits y) ≤ er + 9 then s
        else s.comp (look fuel s.1.j (x >>> er) (y >>> er))

/-! ## The checked jump -/

/-- Apply a block to the exact counts; `none` unless the end certifies it. -/
def jump (j : K) (u v : Nat) (s : PSeg j) : Option (Nat × K × Nat × Nat) :=
  let x := s.1.a * u + s.1.b * v + s.1.e
  let y := s.1.c * u + s.1.d * v + s.1.f
  let N := max s.1.pre s.1.mx
  if 3 ≤ u ∧ (3 : Int) ^ (N + 2) ≤ u + v ∧ 3 ^ (N + 1) ≤ x ∧ 0 ≤ y then some (s.1.n, s.1.j, x.toNat, y.toNat)
  else none

theorem jump_orbit {j : K} {u v n n' : Nat} {s : PSeg j} {t : K × Nat × Nat} (ho : orbit n = some (j, u, v))
    (h : jump j u v s = some (n', t)) : orbit (n + n') = some t := by
  obtain ⟨s, w, hw⟩ := s
  simp only [jump] at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    cases h
    have hm := hw.mxr 0
    have hr := hw.map u v
    obtain ⟨j', u', v', ho', hz, _⟩ := follow w 0 n j u v ho h1 h2 (by simpa using hm) (by rw [hr]; exact h3)
      (by rw [hr]; exact h4)
    rw [hw.len] at ho'
    rw [hr] at hz
    simp only [toZ, Prod.mk.injEq] at hz
    obtain ⟨hj, hu, hv⟩ := hz
    rw [ho', ← hj, ← hu, ← hv]
    simp
  · cases h

/-- The block to try next, for about `want` rounds: none for small counts. -/
def guess (want : Nat) (j : K) (u v : Nat) : PSeg j :=
  let b := max u.log2 v.log2
  let sh := b - want
  if b < 40 then PSeg.one j else look 64 j (Int.ofNat (u >>> sh)) (Int.ofNat (v >>> sh))

/-- Run to round `R` or a little beyond: whole blocks where one is found, single rounds otherwise. -/
def go (R : Nat) : Nat → Nat → K × Nat × Nat → Option (Nat × K × Nat × Nat)
  | 0, n, t => some (n, t)
  | fuel + 1, n, t =>
    if R ≤ n then some (n, t)
    else
      let s := guess (R - n + 64) t.1 t.2.1 t.2.2
      if s.1.n = 0 then
        match next t with
        | none => none
        | some t' => go R fuel (n + 1) t'
      else
        match jump t.1 t.2.1 t.2.2 s with
        | none => none
        | some (n', t') => go R fuel (n + n') t'

theorem go_orbit (R : Nat) : ∀ fuel n t n' t', orbit n = some t → go R fuel n t = some (n', t') →
    orbit n' = some t' := by
  intro fuel
  induction fuel with
  | zero => intro n t n' t' ho h; cases h; exact ho
  | succ fuel ih =>
    intro n t n' t' ho h
    simp only [go] at h
    split at h
    · cases h; exact ho
    · generalize guess (R - n + 64) t.1 t.2.1 t.2.2 = s at h
      split at h
      · split at h
        · cases h
        · rename_i t1 hn
          exact ih _ _ _ _ (by simp only [orbit, ho, Option.bind, hn]) h
      · split at h
        · cases h
        · rename_i n1 t1 hj
          exact ih _ _ _ _ (jump_orbit ho hj) h

/-- The run from round 0 gets to round `R` with first count at least `2^B`. -/
def far (R B : Nat) : Bool :=
  match go R 100000 0 (.p, 3, 0) with
  | none => false
  | some (n, _, u, _) => decide (R ≤ n) && decide (B ≤ u.log2)

/-- **What a successful run proves**: no halt in the first `R` rounds, nor in the first `2^(B+1)` steps. -/
theorem far_sound {R B : Nat} (h : far R B = true) :
    (∀ i, i ≤ R → orbit i ≠ none) ∧ ∃ m c, 2 ^ (B + 1) ≤ m ∧ steps m init = some c := by
  simp only [far] at h
  split at h
  · cases h
  · rename_i n j u v hg
    have ho := go_orbit R _ _ _ _ _ rfl hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    constructor
    · intro i hi
      refine orbit_before (n - i) ?_
      rw [show i + (n - i) = n by omega, ho]
      simp
    · obtain ⟨m, c, hm, hc⟩ := orbit_steps ho
      refine ⟨m, c, Nat.le_trans ?_ hm, hc⟩
      have hu : u ≠ 0 := by have := (orbit_reached n _ ho).1; simp only at this; omega
      have := (Nat.le_log2 hu).1 h.2
      rw [Nat.pow_succ]; omega

end H151747
