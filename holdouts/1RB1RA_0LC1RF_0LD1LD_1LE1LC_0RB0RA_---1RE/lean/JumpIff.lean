import HaltIff

/-!
# 1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE: a halt can only come right after a jump

`HaltIff.lean` proves that the machine halts from blank tape if and only if the orbit of `[1]` under `sweep` fails.
This file shows where it can fail. Lists are written nearest block first, `z :: ns` with `z` the last block (the fuel).

`Inv` says that the next sweep is safe: either `z` is odd (the target is `z` itself), or, scanning left from `z`, the
odd blocks passed all have length at least 3 and are followed by an even block `e`, which is not an empty block
after an empty block or the front (`ScanOK`).

* `inv_step`: from a list in `Inv` the sweep is defined, and its result is again in `Inv`, except at a **jump**: the
  list is `0 :: e :: (x+1) :: rest` (the fuel is used up while the carry `e`, even, still stands next to it) and the
  result is `(e+2) :: x :: rest` (the carry becomes the new even fuel, and the block it was eating keeps the remnant
  `x`).
* `jump_none`: if that result is not in `Inv`, i.e. `¬ ScanOK (x :: rest)`, the very next sweep fails.

Hence **`halts_iff_jump`**: the machine halts from blank tape if and only if the orbit reaches a jump
`0 :: e :: (x+1) :: rest` (e even) with `¬ ScanOK (x :: rest)`; spelled out (`scanOK_cons`): the remnant x is 1;
or x = 0 and the block before it is empty or x is the front block; or x is odd and, scanning on from x towards the
front, a block of length 1 comes before the first even block, or there is no even block, or the first even block is
an empty block after an empty block (or at the front). Everywhere else the rule is safe.

Written by hand; kernel only.
-/

namespace H41677

/-- The scan left from an even fuel is safe: the odd blocks passed have length at least 3, and it stops at an even
block that is not an empty block with an empty block (or nothing) before it. -/
def ScanOK : List Nat → Prop
  | [] => False
  | n :: ns => (n % 2 = 1 ∧ 3 ≤ n ∧ ScanOK ns) ∨ (n % 2 = 0 ∧ (n = 0 → ∃ m ms, ns = m :: ms ∧ 1 ≤ m))

/-- The invariant: the next sweep is safe. -/
def Inv : List Nat → Prop
  | [] => False
  | z :: ns => z % 2 = 1 ∨ ScanOK ns

theorem scanOK_cons (n : Nat) (ns : List Nat) : ScanOK (n :: ns) ↔
    (n % 2 = 1 ∧ 3 ≤ n ∧ ScanOK ns) ∨ (n % 2 = 0 ∧ (n = 0 → ∃ m ms, ns = m :: ms ∧ 1 ≤ m)) := Iff.rfl

/-! ## The cascade over a run of odd blocks -/

/-- The list the cascade leaves after crossing the odd blocks `pre` (nearest first), started from `l :: ls`. -/
def g (l : Nat) (ls : List Nat) : List Nat → List Nat
  | [] => l :: ls
  | o :: pre => (o - 3) :: (pre ++ (l + 3) :: ls)

theorem casc_pre (l : Nat) (ls t : List Nat) : ∀ pre : List Nat, (∀ n ∈ pre, 3 ≤ n) →
    casc (l :: ls) (pre.reverse ++ t) = casc (g l ls pre) t := by
  intro pre
  induction pre generalizing t with
  | nil => intro _; rfl
  | cons o pre ih =>
    intro h
    have ho : 3 ≤ o := h o (List.mem_cons_self ..)
    have h' : ∀ n ∈ pre, 3 ≤ n := fun n hn => h n (List.mem_cons_of_mem _ hn)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih (o :: t) h']
    cases pre with
    | nil =>
      simp only [g, casc, ho, ↓reduceIte, List.nil_append]
    | cons o2 pre =>
      have ho2 : 3 ≤ o2 := h' o2 (List.mem_cons_self ..)
      have h23 : o2 - 3 + 3 = o2 := by omega
      simp only [g, casc, ho, ↓reduceIte, List.cons_append, h23]

theorem casc_nil (h : Nat) (tl : List Nat) : casc (h :: tl) [] = some ((h + 1) :: tl) := rfl

theorem casc_z (h z : Nat) (tl : List Nat) (hz : 2 ≤ z) : casc (h :: tl) [z] = some ((z - 2) :: (h + 3) :: tl) := by
  by_cases h3 : 3 ≤ z
  · simp only [casc, h3, ↓reduceIte]
    congr 2; omega
  · have : z = 2 := by omega
    subst this
    rfl

/-! ## The scan -/

theorem scan_eq (e : Nat) (ns' : List Nat) (he : e % 2 = 0) : ∀ (pre acc : List Nat), (∀ n ∈ pre, n % 2 = 1) →
    scanC (pre ++ e :: ns') acc = fill ns' e (pre.reverse ++ acc) := by
  intro pre
  induction pre with
  | nil => intro acc _; simp [scanC, he]
  | cons o pre ih =>
    intro acc h
    have ho : o % 2 = 1 := h o (List.mem_cons_self ..)
    simp only [List.cons_append, scanC, ho, ↓reduceIte]
    rw [ih (o :: acc) (fun n hn => h n (List.mem_cons_of_mem _ hn))]
    simp

/-- A safe scan splits into the odd blocks passed, the even target, and the rest. -/
theorem scanOK_split : ∀ ns : List Nat, ScanOK ns → ∃ pre e ns', ns = pre ++ e :: ns' ∧
    (∀ n ∈ pre, n % 2 = 1 ∧ 3 ≤ n) ∧ e % 2 = 0 ∧ (e = 0 → ∃ m ms, ns' = m :: ms ∧ 1 ≤ m) := by
  intro ns
  induction ns with
  | nil => intro h; exact h.elim
  | cons n ns ih =>
    intro h
    rcases h with ⟨h1, h3, hs⟩ | ⟨h0, hz⟩
    · obtain ⟨pre, e, ns', rfl, hp, he, hz⟩ := ih hs
      refine ⟨n :: pre, e, ns', rfl, ?_, he, hz⟩
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨h1, h3⟩
      · exact hp m hm
    · exact ⟨[], n, ns, rfl, by simp, h0, hz⟩

theorem scanOK_app (pre : List Nat) (hp : ∀ n ∈ pre, n % 2 = 1 ∧ 3 ≤ n) (rest : List Nat) (h : ScanOK rest) :
    ScanOK (pre ++ rest) := by
  induction pre with
  | nil => exact h
  | cons o pre ih =>
    have ho := hp o (List.mem_cons_self ..)
    exact Or.inl ⟨ho.1, ho.2, ih (fun n hn => hp n (List.mem_cons_of_mem _ hn))⟩

/-- What the cascade leaves after the odd blocks `pre` is a safe scan when the block it started from becomes one. -/
theorem scanOK_g (l : Nat) (ls : List Nat) (pre : List Nat) (hp : ∀ n ∈ pre, n % 2 = 1 ∧ 3 ≤ n)
    (h : ScanOK ((l + 3) :: ls)) : ∀ h' tl, g l ls pre = h' :: tl → ScanOK ((h' + 3) :: tl) := by
  intro h' tl hg
  cases pre with
  | nil =>
    simp only [g, List.cons.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact h
  | cons o pre =>
    simp only [g, List.cons.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    have ho := hp o (List.mem_cons_self ..)
    have : o - 3 + 3 = o := by omega
    rw [this]
    exact Or.inl ⟨ho.1, ho.2, scanOK_app pre (fun n hn => hp n (List.mem_cons_of_mem _ hn)) _ h⟩

/-! ## One sweep from a safe list -/

/-- A jump: the fuel is empty, the carry `e` (even) stands next to it, and the block before it is not empty. -/
def Jump (L S : List Nat) : Prop :=
  ∃ e x rest, L = 0 :: e :: (x + 1) :: rest ∧ e % 2 = 0 ∧ S = (e + 2) :: x :: rest

/-- The sweep from an even fuel `z` (`acc = [z]`, `z ≥ 2`) or an empty one (`acc = []`) over a safe scan. -/
theorem sweep_even (acc : List Nat) (hacc : acc = [] ∨ ∃ z, acc = [z] ∧ 2 ≤ z ∧ z % 2 = 0) (ns : List Nat)
    (hs : ScanOK ns) : ∃ S, scanC ns acc = some S ∧
      (Inv S ∨ (acc = [] ∧ ∃ e x rest, ns = e :: (x + 1) :: rest ∧ e % 2 = 0 ∧ S = (e + 2) :: x :: rest)) := by
  obtain ⟨pre, e, ns', rfl, hp, he, hz⟩ := scanOK_split ns hs
  rw [scan_eq e ns' he pre acc (fun n hn => (hp n hn).1)]
  have hp3 : ∀ n ∈ pre, 3 ≤ n := fun n hn => (hp n hn).2
  -- the turn at e, then the cascade over pre, then the fuel
  have key : ∀ (l : Nat) (ls : List Nat), ScanOK ((l + 3) :: ls) → (pre = [] → acc = [] → l % 2 = 0) →
      ∃ S, casc (l :: ls) (pre.reverse ++ acc) = some S ∧ Inv S := by
    intro l ls hl hodd
    rw [casc_pre l ls acc pre hp3]
    obtain ⟨h', tl, hg⟩ : ∃ h' tl, g l ls pre = h' :: tl := by
      cases pre with
      | nil => exact ⟨l, ls, rfl⟩
      | cons o pre => exact ⟨o - 3, pre ++ (l + 3) :: ls, rfl⟩
    rw [hg]
    rcases hacc with rfl | ⟨z, rfl, hz2, hze⟩
    · refine ⟨(h' + 1) :: tl, casc_nil h' tl, ?_⟩
      -- the new fuel h' + 1 is odd
      left
      cases pre with
      | nil =>
        simp only [g, List.cons.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        have := hodd rfl rfl
        omega
      | cons o pre =>
        simp only [g, List.cons.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        have ho := hp o (List.mem_cons_self ..)
        omega
    · refine ⟨(z - 2) :: (h' + 3) :: tl, casc_z h' z tl hz2, ?_⟩
      exact Or.inr (scanOK_g l ls pre hp hl h' tl hg)
  cases ns' with
  | nil =>
    have he0 : e ≠ 0 := fun h0 => by obtain ⟨m, ms, h, _⟩ := hz h0; cases h
    have hfill : fill [] e (pre.reverse ++ acc) = casc ((e - 2) :: 2 :: []) (pre.reverse ++ acc) := by
      simp only [fill, he0, ↓reduceIte, show ¬ e = 1 by omega, List.tail]
    rw [hfill]
    obtain ⟨S, hS, hI⟩ := key (e - 2) [2] (Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩) (fun _ _ => by omega)
    exact ⟨S, hS, Or.inl hI⟩
  | cons m ms =>
    cases m with
    | zero =>
      have he0 : e ≠ 0 := fun h0 => by obtain ⟨m, ms', h, hm⟩ := hz h0; cases h; omega
      have hfill : fill (0 :: ms) e (pre.reverse ++ acc) = casc ((e - 2) :: 2 :: ms) (pre.reverse ++ acc) := by
        simp only [fill, he0, ↓reduceIte, show ¬ e = 1 by omega, List.tail]
      rw [hfill]
      obtain ⟨S, hS, hI⟩ :=
        key (e - 2) (2 :: ms) (Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩) (fun _ _ => by omega)
      exact ⟨S, hS, Or.inl hI⟩
    | succ x =>
      have hfill : fill ((x + 1) :: ms) e (pre.reverse ++ acc) = casc ((e + 1) :: x :: ms) (pre.reverse ++ acc) :=
        rfl
      rw [hfill]
      by_cases hj : pre = [] ∧ acc = []
      · -- the jump
        obtain ⟨rfl, rfl⟩ := hj
        exact ⟨(e + 2) :: x :: ms, rfl, Or.inr ⟨rfl, e, x, ms, rfl, he, rfl⟩⟩
      · obtain ⟨S, hS, hI⟩ := key (e + 1) (x :: ms) (Or.inr ⟨by omega, by omega⟩)
          (fun h1 h2 => absurd ⟨h1, h2⟩ hj)
        exact ⟨S, hS, Or.inl hI⟩

/-- **One sweep from a safe list**: it is defined, and it gives a safe list unless it is a jump. -/
theorem inv_step (L : List Nat) (h : Inv L) : ∃ S, sweep L = some S ∧ (Inv S ∨ Jump L S) := by
  cases L with
  | nil => exact h.elim
  | cons z ns =>
    by_cases hz : z % 2 = 1
    · -- odd fuel: it is the target
      have hz0 : z ≠ 0 := by omega
      simp only [sweep, hz0, ↓reduceIte, show ¬ z % 2 = 0 by omega]
      cases ns with
      | nil =>
        by_cases h1 : z = 1
        · subst h1; exact ⟨[0, 2], rfl, Or.inl (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · refine ⟨[z - 1, 2], ?_, Or.inl (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
          simp only [fill, hz0, h1, ↓reduceIte, List.tail]
          show casc ((z - 2) :: [2]) [] = _
          rw [casc_nil]; congr 2; omega
      | cons m ms =>
        cases m with
        | succ x => exact ⟨(z + 2) :: x :: ms, rfl, Or.inl (Or.inl (by omega))⟩
        | zero =>
          by_cases h1 : z = 1
          · subst h1; exact ⟨0 :: 2 :: ms, rfl, Or.inl (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
          · refine ⟨(z - 1) :: 2 :: ms, ?_, Or.inl (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
            simp only [fill, hz0, h1, ↓reduceIte, List.tail]
            show casc ((z - 2) :: 2 :: ms) [] = _
            rw [casc_nil]; congr 2; omega
    · have hs : ScanOK ns := h.resolve_left hz
      by_cases hz0 : z = 0
      · subst hz0
        obtain ⟨S, hS, hI⟩ := sweep_even [] (Or.inl rfl) ns hs
        refine ⟨S, hS, ?_⟩
        rcases hI with hI | ⟨_, e, x, rest, rfl, he, rfl⟩
        · exact Or.inl hI
        · exact Or.inr ⟨e, x, rest, rfl, he, rfl⟩
      · obtain ⟨S, hS, hI⟩ := sweep_even [z] (Or.inr ⟨z, rfl, by omega, by omega⟩) ns hs
        refine ⟨S, ?_, ?_⟩
        · simp only [sweep, hz0, ↓reduceIte, show z % 2 = 0 by omega]; exact hS
        · rcases hI with hI | ⟨h', _⟩
          · exact Or.inl hI
          · cases h'

/-! ## After a jump: safe, or the next sweep fails -/

theorem casc_one : ∀ (os ls : List Nat), 1 ∈ os → casc ls os = none := by
  intro os
  induction os with
  | nil => intro _ h; cases h
  | cons n os ih =>
    intro ls h
    cases ls with
    | nil => rfl
    | cons l ls =>
      by_cases h1 : n = 1
      · subst h1; rfl
      · have hm : 1 ∈ os := by
          rcases List.mem_cons.1 h with h | h
          · omega
          · exact h
        by_cases h3 : 3 ≤ n
        · simp only [casc, h3, ↓reduceIte]; exact ih _ hm
        · have : ¬ (n = 2 ∧ os = []) := fun ⟨_, ho⟩ => by subst ho; cases hm
          simp only [casc, h3, this, ↓reduceIte]

theorem fill_one (ns : List Nat) (e : Nat) (os : List Nat) (h : 1 ∈ os) : fill ns e os = none := by
  have hne : os ≠ [] := fun ho => by subst ho; cases h
  unfold fill
  split
  · exact casc_one _ _ h
  · split
    · rfl
    · split
      · simp
      · exact casc_one _ _ h

theorem scan_none : ∀ (ns acc : List Nat), (1 ∈ acc ∨ ¬ ScanOK ns) → scanC ns acc = none := by
  intro ns
  induction ns with
  | nil => intro _ _; rfl
  | cons n ns ih =>
    intro acc h
    by_cases hn : n % 2 = 1
    · simp only [scanC, hn, ↓reduceIte]
      apply ih
      rcases h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · by_cases h3 : 3 ≤ n
        · right; intro hs; exact h (Or.inl ⟨hn, h3, hs⟩)
        · left; have : n = 1 := by omega
          subst this; exact List.mem_cons_self ..
    · simp only [scanC, hn, ↓reduceIte]
      rcases h with h | h
      · exact fill_one ns n acc h
      · have hn0 : n = 0 := by
          exact Classical.byContradiction fun hne => h (Or.inr ⟨by omega, fun h0 => absurd h0 hne⟩)
        subst hn0
        have hz : ¬ ∃ m ms, ns = m :: ms ∧ 1 ≤ m := fun hx => h (Or.inr ⟨rfl, fun _ => hx⟩)
        cases ns with
        | nil => rfl
        | cons m ms =>
          cases m with
          | zero => rfl
          | succ x => exact absurd ⟨x + 1, ms, rfl, by omega⟩ hz

theorem jump_sweep (e x : Nat) (rest : List Nat) (he : e % 2 = 0) :
    sweep (0 :: e :: (x + 1) :: rest) = some ((e + 2) :: x :: rest) := by
  simp only [sweep, ↓reduceIte, scanC, he]
  rfl

theorem jump_none (e x : Nat) (rest : List Nat) (he : e % 2 = 0) (h : ¬ ScanOK (x :: rest)) :
    sweep ((e + 2) :: x :: rest) = none := by
  have h0 : e + 2 ≠ 0 := by omega
  have he2 : (e + 2) % 2 = 0 := by omega
  simp only [sweep, h0, he2, ↓reduceIte]
  exact scan_none _ _ (Or.inr h)

/-! ## The theorem -/

/-- A jump whose result is not safe. -/
def BadJump (L : List Nat) : Prop :=
  ∃ e x rest, L = 0 :: e :: (x + 1) :: rest ∧ e % 2 = 0 ∧ ¬ ScanOK (x :: rest)

theorem orbit_safe (hno : ∀ k L, orbit k = some L → ¬ BadJump L) : ∀ k, ∃ L, orbit k = some L ∧ Inv L := by
  intro k
  induction k with
  | zero => exact ⟨[1], rfl, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨L, hL, hI⟩ := ih
    obtain ⟨S, hS, hS'⟩ := inv_step L hI
    refine ⟨S, by simp only [orbit, hL, Option.bind_some, hS], ?_⟩
    rcases hS' with hS' | ⟨e, x, rest, rfl, he, rfl⟩
    · exact hS'
    · by_cases hok : ScanOK (x :: rest)
      · exact Or.inr hok
      · exact absurd ⟨e, x, rest, rfl, he, hok⟩ (hno k _ hL)

/-- **The machine halts from blank tape if and only if its block-list orbit reaches a jump
`0 :: e :: (x+1) :: rest` (e even) whose remnant list `x :: rest` is not a safe scan.** -/
theorem halts_iff_jump : HaltsFromBlank ↔ ∃ k L, orbit k = some L ∧ BadJump L := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hn => ?_
    have hno : ∀ k L, orbit k = some L → ¬ BadJump L := fun k L h hb => hn ⟨k, L, h, hb⟩
    obtain ⟨k, hk⟩ := halts_iff.1 hh
    obtain ⟨L, hL, _⟩ := orbit_safe hno k
    rw [hL] at hk; cases hk
  · rintro ⟨k, L, hL, e, x, rest, rfl, he, hb⟩
    refine halts_iff.2 ⟨k + 2, ?_⟩
    have h1 : orbit (k + 1) = some ((e + 2) :: x :: rest) := by
      show (orbit k).bind sweep = _
      rw [hL]; exact jump_sweep e x rest he
    show (orbit (k + 1)).bind sweep = none
    rw [h1]; exact jump_none e x rest he hb

end H41677
