import TM.Basic

/-!
# Whole blocks of rounds for the maps that subtract the smaller count and triple it

Some machines run in rounds on two counts `(u, v)` in one of two families:

* `u < v`:      `(u, v) ↦ (3u + κ, v - u - 1)`, the family stays (a *subtraction*);
* `u ≥ v + 2`:  `(u, v) ↦ (3v + β, u - v - 2)`, the family changes (a *turn*);
* `u = v` or `u = v + 1`: halt,

with `κ`, `β` depending on the family (`Par`).  `mv` applies one of the two moves WITHOUT looking at which count is
larger, and `run` applies a word of them.

**The size law** (`follow`): if a word starts at a pair with `u + v + 3 ≥ 2·3^(N+3)`, has at most `N` subtractions in a
row, and ends with `u ≥ 3^(N+3)` and `v ≥ 0`, then every move of the word was the right one, and the orbit runs through
the word without a halt.  Reason: a wrong move makes `v` negative with `u` large (`Neg`), and from then on either `v`
stays negative or `u` is small with `v` large (`Small`), and `N` subtractions do not make `u` large again.

**The blocks**: a `Seg` is what a word of moves does, as one affine map; `PSeg` carries the proof along, so the search
`look`, which reads the leading digits of the counts and finds the moves they force, is free to guess.  Only `jump`
matters for truth: it applies a block to the exact counts and accepts it by the size law.  `far P s R B` runs `R`
rounds and checks that `u` ends with more than `B` binary digits (`far_sound`).

Used by 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE and 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA.  The first version, for
1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD alone, is lean/Sizes.lean and lean/Blocks.lean of its folder.
-/

namespace TM.PairBlocks

/-- The constants of a map, for the families `false` and `true`.  `δ` is an offset that makes `u + v + δ` (family
`false`), `u + v` (family `true`) grow in every round. -/
structure Par where
  κ₀ : Int
  κ₁ : Int
  β₀ : Int
  β₁ : Int
  δ : Int
  hκ₀ : 2 ≤ κ₀ ∧ κ₀ ≤ 11
  hκ₁ : 2 ≤ κ₁ ∧ κ₁ ≤ 11
  hβ₀ : -1 ≤ β₀ ∧ β₀ ≤ 19
  hβ₁ : -1 ≤ β₁ ∧ β₁ ≤ 19
  hδ : 0 ≤ δ ∧ δ ≤ 3 ∧ 2 + δ ≤ β₀ ∧ 2 ≤ β₁ + δ

variable (P : Par)

@[inline] def Par.κ (P : Par) (j : Bool) : Int := if j then P.κ₁ else P.κ₀
@[inline] def Par.β (P : Par) (j : Bool) : Int := if j then P.β₁ else P.β₀

theorem Par.hκ (j : Bool) : 2 ≤ P.κ j ∧ P.κ j ≤ 11 := by cases j; exact P.hκ₀; exact P.hκ₁
theorem Par.hβ (j : Bool) : -1 ≤ P.β j ∧ P.β j ≤ 19 := by cases j; exact P.hβ₀; exact P.hβ₁

/-- A round start: the family and the two counts. -/
abbrev St := Bool × Int × Int

/-- One round; `none` when it halts. -/
def next : St → Option St
  | (j, u, v) =>
    if u = v ∨ u = v + 1 then none
    else if u < v then some (j, 3 * u + P.κ j, v - u - 1)
    else some (!j, 3 * v + P.β j, u - v - 2)

/-- The orbit from `s`. -/
def orbit (s : St) : Nat → Option St
  | 0 => some s
  | n + 1 => (orbit s n).bind (next P)

/-- One formal move: `true` is a subtraction (the family stays), `false` a turn (the family changes). -/
def mv : Bool → St → St
  | true, (j, u, v) => (j, 3 * u + P.κ j, v - u - 1)
  | false, (j, u, v) => (!j, 3 * v + P.β j, u - v - 2)

def run : List Bool → St → St
  | [], s => s
  | b :: w, s => run w (mv P b s)

theorem run_append (w w' : List Bool) (s) : run P (w ++ w') s = run P w' (run P w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih _

/-- The number of subtractions at the end of a word, when `k` came just before it. -/
def fin : Nat → List Bool → Nat
  | k, [] => k
  | k, true :: w => fin (k + 1) w
  | _, false :: w => fin 0 w

/-- The longest row of subtractions in a word, when `k` came just before it. -/
def mxr : Nat → List Bool → Nat
  | k, [] => k
  | k, true :: w => mxr (k + 1) w
  | k, false :: w => max k (mxr 0 w)

theorem le_mxr (w : List Bool) : ∀ k, k ≤ mxr k w ∧ fin k w ≤ mxr k w := by
  induction w with
  | nil => intro k; simp [mxr, fin]
  | cons b w ih =>
    intro k
    cases b
    · have := ih 0; simp only [mxr, fin]; omega
    · have := ih (k + 1); simp only [mxr, fin]; omega

theorem fin_append (w w' : List Bool) : ∀ k, fin k (w ++ w') = fin (fin k w) w' := by
  induction w with
  | nil => intro k; rfl
  | cons b w ih => intro k; cases b <;> exact ih _

theorem mxr_append (w w' : List Bool) : ∀ k, mxr k (w ++ w') = max (mxr k w) (mxr (fin k w) w') := by
  induction w with
  | nil => intro k; have := (le_mxr w' k).1; simp only [List.nil_append, mxr, fin]; omega
  | cons b w ih =>
    intro k
    cases b
    · simp only [List.cons_append, mxr, fin, ih]; omega
    · simp only [List.cons_append, mxr, fin, ih]

/-- A pair after a wrong move, `k` subtractions after the last turn: `v` negative with `u` large, or `u` small with
`v` large. -/
def Bad (M : Int) (k : Nat) (s : St) : Prop :=
  (M ≤ s.2.1 ∧ s.2.2 ≤ -1) ∨ (s.2.1 + 6 ≤ 3 ^ (k + 3) ∧ M ≤ s.2.2 + 3 ^ (k + 3))

theorem pow_mono {k N : Nat} (h : k ≤ N) : (3 : Int) ^ (k + 3) ≤ 3 ^ (N + 3) := by
  have h' : 3 ^ (k + 3) ≤ 3 ^ (N + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast h'

theorem pow_big (k : Nat) : (27 : Int) ≤ 3 ^ (k + 3) := by
  have h := pow_mono (Nat.zero_le k); simpa using h

/-- A wrong pair stays wrong. -/
theorem bad_mv {N k : Nat} (hk : k ≤ N) (s) (h : Bad (2 * 3 ^ (N + 3)) k s) :
    Bad (2 * 3 ^ (N + 3)) (k + 1) (mv P true s) ∧ Bad (2 * 3 ^ (N + 3)) 0 (mv P false s) := by
  have h1 := pow_mono hk
  have h2 := pow_big k
  have e2 : (3 : Int) ^ (k + 1 + 3) = 3 * 3 ^ (k + 3) := by
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Int.pow_succ]; omega
  obtain ⟨j, u, v⟩ := s
  have hκ := P.hκ j
  have hβ := P.hβ j
  simp only [mv, Bad, e2] at h ⊢
  have e0 : (3 : Int) ^ (0 + 3) = 27 := by decide
  rw [e0]
  generalize (3 : Int) ^ (k + 3) = x at *
  generalize (3 : Int) ^ (N + 3) = y at *
  constructor <;> omega

theorem bad_run {N : Nat} (w : List Bool) : ∀ k s, mxr k w ≤ N → Bad (2 * 3 ^ (N + 3)) k s →
    ∃ k', k' ≤ N ∧ Bad (2 * 3 ^ (N + 3)) k' (run P w s) := by
  induction w with
  | nil => intro k s hm h; exact ⟨k, hm, h⟩
  | cons b w ih =>
    intro k s hm h
    have hl := (le_mxr (b :: w) k).1
    have hb := bad_mv P (by omega) s h
    cases b
    · simp only [mxr] at hm; exact ih 0 _ (by omega) hb.2
    · simp only [mxr] at hm; exact ih (k + 1) _ hm hb.1

/-- A wrong pair is not a good end. -/
theorem bad_end {N k : Nat} (hk : k ≤ N) (s : St) (h : Bad (2 * 3 ^ (N + 3)) k s) :
    ¬(3 ^ (N + 3) ≤ s.2.1 ∧ 0 ≤ s.2.2) := by
  have h1 := pow_mono hk
  simp only [Bad] at h
  generalize (3 : Int) ^ (k + 3) = x at *
  generalize (3 : Int) ^ (N + 3) = y at *
  omega

/-- The round starts that occur: `v ≥ 0` and `u ≥ -1`. -/
def Dom (s : St) : Prop := -1 ≤ s.2.1 ∧ 0 ≤ s.2.2

/-- The size that grows in every round. -/
def size (s : St) : Int := s.2.1 + s.2.2 + if s.1 then 0 else P.δ

theorem next_dom {s t : St} (hd : Dom s) (h : next P s = some t) : Dom t := by
  obtain ⟨j, u, v⟩ := s
  have hκ := P.hκ j
  have hβ := P.hβ j
  simp only [Dom] at *
  simp only [next] at h
  split at h
  · cases h
  · split at h <;> (cases h; dsimp only; omega)

theorem orbit_dom {s : St} (hd : Dom s) : ∀ n t, orbit P s n = some t → Dom t := by
  intro n
  induction n with
  | zero => intro t h; cases h; exact hd
  | succ n ih =>
    intro t h
    simp only [orbit] at h
    cases ho : orbit P s n with
    | none => rw [ho] at h; cases h
    | some r => rw [ho] at h; exact next_dom P (ih r ho) h

/-- From a large true pair, a move is either the move of `next` (and the size does not drop) or a wrong one. -/
theorem good_mv {M : Int} (hM : 54 ≤ M) (b : Bool) (s : St) (hd : Dom s) (hs : M + 3 ≤ size P s) :
    (next P s = some (mv P b s) ∧ M + 3 ≤ size P (mv P b s)) ∨ (∀ k, Bad M k (mv P b s)) := by
  obtain ⟨j, u, v⟩ := s
  have hκ := P.hκ j
  have hδ := P.hδ
  simp only [Dom, size] at *
  cases b
  · by_cases h : v + 2 ≤ u
    · left
      refine ⟨by simp only [next, mv]; rw [ite_eq_right (by omega), ite_eq_right (by omega)], ?_⟩
      cases j <;> simp only [mv, Par.β, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at * <;>
        omega
    · right; intro k; left
      have hβ := P.hβ j
      cases j <;> simp only [mv, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
  · by_cases h : u < v
    · left
      refine ⟨by simp only [next, mv]; rw [ite_eq_right (by omega), ite_eq_left h], ?_⟩
      cases j <;> simp only [mv, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
    · right; intro k; left
      cases j <;> simp only [mv, Bool.false_eq_true, ite_true, ite_false] at * <;> omega

/-- **The size law.** -/
theorem follow {N : Nat} {s₀ : St} (w : List Bool) : ∀ (k n : Nat) (s : St), orbit P s₀ n = some s → Dom s →
    (2 * 3 ^ (N + 3) : Int) + 3 ≤ size P s → mxr k w ≤ N →
    3 ^ (N + 3) ≤ (run P w s).2.1 → 0 ≤ (run P w s).2.2 → orbit P s₀ (n + w.length) = some (run P w s) := by
  have h9 : (54 : Int) ≤ 2 * 3 ^ (N + 3) := by have := pow_big N; omega
  induction w with
  | nil => intro k n s ho _ _ _ _ _; exact ho
  | cons b w ih =>
    intro k n s ho hd hs hm h1 h2
    rcases good_mv P h9 b s hd hs with ⟨hn, hs'⟩ | hb
    · have ho' : orbit P s₀ (n + 1) = some (mv P b s) := by simp only [orbit, ho, Option.bind, hn]
      simp only [run] at h1 h2 ⊢
      have hm' : mxr (if b then k + 1 else 0) w ≤ N := by
        cases b
        · simp only [mxr] at hm; simp only [Bool.false_eq_true, ite_false]; omega
        · simpa only [mxr, ite_true] using hm
      have := ih _ (n + 1) _ ho' (next_dom P hd hn) hs' hm' h1 h2
      rwa [show n + 1 + w.length = n + (b :: w).length by simp only [List.length_cons]; omega] at this
    · exfalso
      cases b
      · obtain ⟨k', hk', hb'⟩ := bad_run P (N := N) w 0 _ (by simp only [mxr] at hm; omega) (hb 0)
        exact bad_end hk' _ hb' ⟨h1, h2⟩
      · obtain ⟨k', hk', hb'⟩ := bad_run P (N := N) w (k + 1) _ (by simpa only [mxr] using hm) (hb (k + 1))
        exact bad_end hk' _ hb' ⟨h1, h2⟩

theorem orbit_before {s : St} {n : Nat} : ∀ i, orbit P s (n + i) ≠ none → orbit P s n ≠ none := by
  intro i
  induction i with
  | zero => exact id
  | succ i ih => intro h; exact ih fun h' => h (by rw [← Nat.add_assoc]; simp only [orbit, h', Option.bind])

/-! ## Blocks -/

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
  j : Bool
  pre : Nat
  suf : Nat
  mx : Nat
  all : Bool

structure Is (P : Par) (j : Bool) (s : Seg) (w : List Bool) : Prop where
  len : w.length = s.n
  map : ∀ u v, run P w (j, u, v) = (s.j, s.a * u + s.b * v + s.e, s.c * u + s.d * v + s.f)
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

theorem Is.comp {j : Bool} {s t : Seg} {w w' : List Bool} (h : Is P j s w) (h' : Is P s.j t w') :
    Is P j (s.comp t) (w ++ w') where
  len := by simp only [List.length_append, h.len, h'.len, Seg.comp]
  map u v := by
    rw [run_append, h.map, h'.map]
    simp only [Seg.comp, Prod.mk.injEq, true_and]
    constructor <;> grind
  fin k := by
    have h1 := h.fin k
    have h2 := h'.fin (PairBlocks.fin k w)
    rw [fin_append]
    simp only [Seg.comp]
    rcases Bool.eq_false_or_eq_true s.all with p | p <;> rcases Bool.eq_false_or_eq_true t.all with q | q <;>
      simp only [p, q, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
  mxr k := by
    have h1 := h.fin k
    have h2 := h'.mxr (PairBlocks.fin k w)
    have h3 := h.mxr k
    rw [mxr_append]
    simp only [Seg.comp]
    rcases Bool.eq_false_or_eq_true s.all with p | p <;> simp only [p, Bool.false_eq_true, ite_true, ite_false] at * <;> omega

/-- The block of no moves, and the two single moves. -/
def Seg.one (j : Bool) : Seg := ⟨1, 0, 0, 1, 0, 0, 0, j, 0, 0, 0, true⟩
@[inline] def Seg.sub (P : Par) (j : Bool) : Seg := ⟨3, 0, -1, 1, P.κ j, -1, 1, j, 1, 1, 0, true⟩
@[inline] def Seg.turn (P : Par) (j : Bool) : Seg := ⟨0, 3, 1, -1, P.β j, -2, 1, !j, 0, 0, 0, false⟩

theorem is_one (j : Bool) : Is P j (Seg.one j) [] :=
  ⟨rfl, fun u v => by simp [run, Seg.one], fun k => by simp [PairBlocks.fin, Seg.one],
    fun k => by simp [PairBlocks.mxr, Seg.one]⟩

theorem is_sub (j : Bool) : Is P j (Seg.sub P j) [true] := by
  exact ⟨rfl, fun u v => by simp only [run, mv, Seg.sub, Prod.mk.injEq, true_and]; omega,
    fun k => by simp [PairBlocks.fin, Seg.sub], fun k => by simp [PairBlocks.mxr, Seg.sub]⟩

theorem is_turn (j : Bool) : Is P j (Seg.turn P j) [false] := by
  exact ⟨rfl, fun u v => by simp only [run, mv, Seg.turn, Prod.mk.injEq, true_and]; omega,
    fun k => by simp [PairBlocks.fin, Seg.turn], fun k => by simp [PairBlocks.mxr, Seg.turn]⟩

/-- A block together with the proof that some word does it. -/
def PSeg (P : Par) (j : Bool) := { s : Seg // ∃ w, Is P j s w }

def PSeg.one (j : Bool) : PSeg P j := ⟨Seg.one j, _, is_one P j⟩

@[inline] def PSeg.comp {P : Par} {j : Bool} (s : PSeg P j) (t : PSeg P s.1.j) : PSeg P j :=
  ⟨s.1.comp t.1, let ⟨_, h⟩ := s.2; let ⟨_, h'⟩ := t.2; ⟨_, Is.comp P h h'⟩⟩

/-! ## The search (nothing here needs to be right) -/

/-- Rounds from two short numbers `u, v`, as long as the digits below them cannot change the next move. -/
def short {j : Bool} : Nat → Int → Int → PSeg P j → PSeg P j
  | 0, _, _, s => s
  | fuel + 1, u, v, s =>
    let er : Int := 2 * (s.1.a.natAbs + s.1.b.natAbs + s.1.c.natAbs + s.1.d.natAbs + s.1.e.natAbs + s.1.f.natAbs) + 20
    let df := u - v
    if df < er ∧ -er < df then s
    else if df < 0 then short fuel (3 * u + P.κ s.1.j) (v - u - 1) (s.comp ⟨_, _, is_sub P _⟩)
    else short fuel (3 * v + P.β s.1.j) (u - v - 2) (s.comp ⟨_, _, is_turn P _⟩)

@[inline] def bits (x : Int) : Nat := x.natAbs.log2

/-- The block forced by the leading digits of `u, v`: half of the digits first, then again on the result. -/
def look : Nat → (j : Bool) → Int → Int → PSeg P j
  | 0, j, _, _ => PSeg.one P j
  | fuel + 1, j, u, v =>
    let n := max (bits u) (bits v)
    if n ≤ 28 then short P 60 u v (PSeg.one P j)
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
def jump (s : St) (b : PSeg P s.1) : Option (Nat × St) :=
  let x := b.1.a * s.2.1 + b.1.b * s.2.2 + b.1.e
  let y := b.1.c * s.2.1 + b.1.d * s.2.2 + b.1.f
  let N := max b.1.pre b.1.mx
  if (2 * 3 ^ (N + 3) : Int) + 3 ≤ size P s ∧ 3 ^ (N + 3) ≤ x ∧ 0 ≤ y then some (b.1.n, b.1.j, x, y)
  else none

theorem jump_orbit {s₀ s t : St} {n n' : Nat} {b : PSeg P s.1} (ho : orbit P s₀ n = some s) (hd : Dom s)
    (h : jump P s b = some (n', t)) : orbit P s₀ (n + n') = some t := by
  obtain ⟨b, w, hw⟩ := b
  obtain ⟨j, u, v⟩ := s
  simp only [jump] at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := hc
    cases h
    have hm := hw.mxr 0
    have hr := hw.map u v
    have := follow P w 0 n _ ho hd h1 (by simpa using hm) (by rw [hr]; exact h2) (by rw [hr]; exact h3)
    rwa [hw.len, hr] at this
  · cases h

/-- The block to try next, for about `want` rounds: none for small counts. -/
def guess (want : Nat) (j : Bool) (u v : Int) : PSeg P j :=
  let b := max (bits u) (bits v)
  let sh := b - want
  if b < 40 then PSeg.one P j else look P 64 j (u >>> sh) (v >>> sh)

/-- Run to round `R` or a little beyond: whole blocks where one is found and accepted, single rounds otherwise. -/
def go (R : Nat) : Nat → Nat → St → Option (Nat × St)
  | 0, n, s => some (n, s)
  | fuel + 1, n, s =>
    if R ≤ n then some (n, s)
    else
      let b := guess P (R - n + 64) s.1 s.2.1 s.2.2
      if b.1.n = 0 then
        match next P s with
        | none => none
        | some s' => go R fuel (n + 1) s'
      else
        match jump P s b with
        | none =>
          match next P s with
          | none => none
          | some s' => go R fuel (n + 1) s'
        | some (n', s') => go R fuel (n + n') s'

theorem go_orbit {s₀ : St} (hd : Dom s₀) (R : Nat) : ∀ fuel n s n' s', orbit P s₀ n = some s →
    go P R fuel n s = some (n', s') → orbit P s₀ n' = some s' := by
  intro fuel
  induction fuel with
  | zero => intro n s n' s' ho h; cases h; exact ho
  | succ fuel ih =>
    intro n s n' s' ho h
    simp only [go] at h
    split at h
    · cases h; exact ho
    · generalize guess P (R - n + 64) s.1 s.2.1 s.2.2 = b at h
      split at h
      · split at h
        · cases h
        · rename_i s1 hn
          exact ih _ _ _ _ (by simp only [orbit, ho, Option.bind, hn]) h
      · split at h
        · split at h
          · cases h
          · rename_i s1 hn
            exact ih _ _ _ _ (by simp only [orbit, ho, Option.bind, hn]) h
        · rename_i n1 s1 hj
          exact ih _ _ _ _ (jump_orbit P ho (orbit_dom P hd n s ho) hj) h

/-- The run from `s` gets to round `R` with first count at least `2^B`. -/
def far (s : St) (R B : Nat) : Bool :=
  match go P R 100000 0 s with
  | none => false
  | some (n, _, u, _) => decide (R ≤ n) && decide (0 < u) && decide (B ≤ u.toNat.log2)

/-- **What a successful run proves**: no halt in the first `R` rounds, and a round start with `u ≥ 2^B`. -/
theorem far_sound {s : St} {R B : Nat} (hd : Dom s) (h : far P s R B = true) :
    (∀ i, i ≤ R → orbit P s i ≠ none) ∧ ∃ n j u v, orbit P s n = some (j, u, v) ∧ 2 ^ B ≤ u.toNat := by
  simp only [far] at h
  split at h
  · cases h
  · rename_i n j u v hg
    have ho := go_orbit P hd R _ _ _ _ _ rfl hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    constructor
    · intro i hi
      refine orbit_before P (n - i) ?_
      rw [show i + (n - i) = n by omega, ho]
      simp
    · exact ⟨n, j, u, v, ho, (Nat.le_log2 (by omega)).1 h.2⟩

/-! ## A tape written far out needs many steps -/

section
variable {Q : Type} (tr : Q → Bool → Option (Bool × Dir × Q))

/-- After `n` steps from a tape blank beyond `k`, the tape is blank beyond `k + n`. -/
theorem support {c : Cfg Q} : ∀ (n k : Nat) (d : Cfg Q), (∀ i, k ≤ i → c.l i = false ∧ c.r (i + 1) = false) →
    TM.steps tr n c = some d → ∀ i, k + n ≤ i → d.l i = false ∧ d.r (i + 1) = false := by
  intro n
  induction n generalizing c with
  | zero => intro k d h hd i hi; cases hd; exact h i (by omega)
  | succ n ih =>
    intro k d h hd i hi
    simp only [TM.steps] at hd
    cases hs : TM.step tr c with
    | none => rw [hs] at hd; cases hd
    | some c' =>
      rw [hs] at hd
      refine ih (k + 1) d ?_ hd i (by omega)
      intro i hi
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [TM.step] at hs
      split at hs
      · cases hs
      · cases hs; exact ⟨(h i (by omega)).1, (h (i + 1 + 1) (by omega)).2⟩
      · cases hs; exact ⟨(h (i + 1 + 1) (by omega)).1, (h i (by omega)).2⟩

theorem rep_pair (s : Tape) : ∀ n i, i < 2 * n → rep n [true, true] s i = true := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => exact ih i (by omega)

theorem rep_one (s : Tape) : ∀ n i, i < n → rep n [true] s i = true := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    match i with
    | 0 => rfl
    | i + 1 => exact ih i (by omega)

theorem rep_pairs (s : Tape) : ∀ n, rep n [true, true] s = rep (2 * n) [true] s := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, rep_succ, rep_succ, rep_succ, ih]; rfl

theorem rep_one_after (s : Tape) : ∀ n i, rep n [true] s (n + i) = s i := by
  intro n
  induction n with
  | zero => intro i; rw [Nat.zero_add]; rfl
  | succ n ih => intro i; rw [show n + 1 + i = (n + i) + 1 by omega]; exact ih i

end

end TM.PairBlocks
