import TripMap
import TM.RLE

/-!
# The queue of blocks as a program, one visit of the left end at a time

`TripMap.lean`: the machine is a map on (k, word), one trip after another.  At a visit of the left end the word is a row of clean blocks
`1^b 00 1 00` (b odd) and then a short irregular part.  In three trips the changed place gets past one clean block, which gains 6 ones
(`sweep`); so the program keeps the clean blocks in a queue, adds 6 to all of them at once, and carries out only the few trips that are left for
the irregular part (`trips`).  It counts the steps from below: a trip that turns back behind n words costs at least 8n steps.

`check_spec`: if `check` says so, the machine makes that many steps from blank tape without a halt.
-/

namespace H41852

open TM

/-! ## The program -/

/-- n ones and then z zeros -/
abbrev P := Nat × Nat

/-- the trip turns back at the first pair, which is not (odd, 2) -/
def stop1 : P → List P → Option (List P)
  | (n, z), t =>
    if n % 2 = 0 then
      match z, t with
      | 0, [] => some [(n + 3, 0)]
      | 0, _ :: _ => none
      | 1, (n', z') :: t => some ((n + 3 + n', z') :: t)
      | z + 1, t => some ((n + 3, z) :: t)
    else
      match z, t with
      | 0, [] => some [(n, 2), (3, 0)]
      | 0, _ :: _ => none
      | 1, [] => some [(n, 2), (3, 0)]
      | 1, (0, _) :: _ => none
      | 1, (1, z') :: t => some ((n, 2) :: (1, z' + 1) :: t)
      | 1, (n' + 2, z') :: t => some ((n, 2) :: (1, 1) :: (n' + 1, z') :: t)
      | 2, _ => none
      | 3, (n', z') :: t => some ((n, 2) :: (3 + n', z') :: t)
      | z + 3, t => some ((n, 2) :: (3, z) :: t)

/-- `j` trips; the pairs passed so far are kept on the left, last one first -/
def trips : Nat → Nat → List P → List P → Option (List P)
  | 0, _, _, _ => none
  | _ + 1, 0, l, r => some (l.reverseAux r)
  | f + 1, j + 1, l, [] => trips f j l [(3, 0)]
  | f + 1, j + 1, l, (n, z) :: r =>
    if n % 2 = 1 ∧ z = 2 then trips f (j + 1) ((n, z) :: l) r else
    match stop1 (n, z) r with
    | some r' => trips f j l r'
    | none => none

/-- `b`: the first block.  Then the clean blocks, first `front`, then `back` from its end; the entry `s` is a block of `6 t - s` ones.  Then the
irregular part `e`.  `m` clean blocks, `a` the sum of their entries, `d` the sum weighted by the number of blocks behind. -/
structure St' where
  b : Nat
  front : List Nat
  back : List Nat
  m : Nat
  a : Nat
  d : Nat
  t : Nat
  e : List P

/-- give clean blocks at the end back to the irregular part until at most `x` are left -/
def shrink (x : Nat) : Nat → St' → Option St'
  | 0, _ => none
  | f + 1, q =>
    if q.m ≤ x then some q else
    match q.back with
    | s :: back => shrink x f { q with back := back, m := q.m - 1, a := q.a - s, d := q.d - (q.a - s), e := (6 * q.t - s, 2) :: (1, 2) :: q.e }
    | [] => none

/-- take clean blocks from the irregular part -/
def grow : Nat → St' → St'
  | 0, q => q
  | f + 1, q =>
    match q.e with
    | (n, 2) :: (1, 2) :: e =>
      if n % 2 = 1 ∧ n ≤ 6 * q.t then
        let s := 6 * q.t - n
        grow f { q with back := s :: q.back, m := q.m + 1, a := q.a + s, d := q.d + q.a, e := e }
      else q
    | _ => q

/-- fill the front of the queue from its back, leaving some blocks there -/
def refill (q : St') : St' :=
  match q.front with
  | [] => let k := min 64 (q.back.length / 2); { q with front := (q.back.drop k).reverse, back := q.back.take k }
  | _ => q

/-- one visit; the second number is a lower bound for a twelfth of its steps -/
def visit1 (q : St') : Option (St' × Nat) :=
  let N := (q.b + 1) / 2 + 1
  if q.b % 2 = 0 then none else
  match shrink ((N - 1) / 3) 1000000 q with
  | none => none
  | some q =>
    let c := (6 * q.t + 9) * (q.m * (q.m - 1) / 2) - q.d
    match trips 1000000 (N - 3 * q.m) [] ((1, 3) :: q.e) with
    | some ((1, 2) :: e) =>
      let q := refill (grow 1000000 { q with t := q.t + 1, e := e })
      match q.front with
      | s :: front => some ({ q with b := 6 * q.t - s + 2, front := front, m := q.m - 1, a := q.a - s, d := q.d - (q.m - 1) * s }, c)
      | [] => none
    | _ => none

/-- the state for a first block and pairs, all of them still in the irregular part -/
def start (b : Nat) (e : List P) : St' := refill (grow 1000000 ⟨b, [], [], 0, 0, 0, 10000, e⟩)

def visits (goal : Nat) : Nat → St' → Nat → Bool
  | 0, _, _ => false
  | f + 1, q, n =>
    if goal ≤ 12 * n then true else
    match visit1 q with
    | some (q, c) => visits goal f q (n + c)
    | none => false

/-! ### The start -/

/-- the map until its counter is 0 for the `v`-th time -/
def runMap : Nat → Nat → Nat × List Bool → Option (List Bool)
  | 0, _, _ => none
  | f + 1, v, s =>
    match next s with
    | none => none
    | some (0, r) => if v = 0 then some r else runMap f (v - 1) (0, r)
    | some s => runMap f v s

def pairs : Nat → List Bool → List P
  | 0, _ => []
  | _, [] => []
  | f + 1, r =>
    let o := r.takeWhile (· == true); let r := r.drop o.length
    let z := r.takeWhile (· == false); (o.length, z.length) :: pairs f (r.drop z.length)

def dP : List P → List Bool
  | [] => []
  | (n, z) :: t => List.replicate n true ++ (List.replicate z false ++ dP t)

def check (goal v fuel : Nat) : Bool :=
  match runMap fuel v (3, []) with
  | none => false
  | some r => match pairs 1000000 (last r) with
    | (b, 2) :: (1, 2) :: e =>
      if last r = dP ((b, 2) :: (1, 2) :: e) then visits goal fuel (start b e) 0 else false
    | _ => false

/-! ## The program is right -/

abbrev Rg : Config → Config → Nat → Prop := ReachGe trans

theorem plus_rg {c c' : Config} (h : Pl c c') : Rg c c' 0 := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, Nat.zero_le _, h⟩

/-! ### Trips on words, with a lower bound for the steps -/

/-- the words 11 and 100 that a trip passes -/
def toks : List Bool → Nat
  | true :: true :: x => toks x + 1
  | true :: false :: false :: x => toks x + 1
  | _ => 0

theorem trip_rg (r : List Bool) : ∀ (h : Bool) (L : Tape),
    Rg ⟨cons true (cons h L), wd r, .D⟩ ⟨L, cons h (wd (turn r)), .D⟩ (8 * toks r) := by
  induction r using turn.induct with
  | case4 x ih =>
    intro h L
    have := ((ReachGe.of_steps trans (t_eleven (cons h L) (wd x))).trans trans (ih false _)).trans trans
      (ReachGe.of_steps trans (t_eleven_back h L _))
    refine ReachGe.mono trans this ?_
    show 8 * (toks x + 1) ≤ _
    omega
  | case6 x ih =>
    intro h L
    have := ((ReachGe.of_steps trans (t_hundred (cons true (cons h L)) (wd x))).trans trans (ih false _)).trans trans
      (ReachGe.of_steps trans (t_hundred_back h L _))
    refine ReachGe.mono trans this ?_
    show 8 * (toks x + 1) ≤ _
    omega
  | _ => exact fun h L => plus_rg (trip _ h L)

/-- `n` trips -/
def it : Nat → List Bool → List Bool
  | 0, r => r
  | n + 1, r => it n (rw_ r)

/-- the words they pass -/
def cost : Nat → List Bool → Nat
  | 0, _ => 0
  | n + 1, r => toks r + cost n (rw_ r)

theorem it_add : ∀ (a b : Nat) (r : List Bool), it (a + b) r = it b (it a r)
  | 0, b, r => by simp [it]
  | a + 1, b, r => by rw [show a + 1 + b = (a + b) + 1 by omega]; exact it_add a b _

theorem cost_add : ∀ (a b : Nat) (r : List Bool), cost (a + b) r = cost a r + cost b (it a r)
  | 0, b, r => by simp [it, cost]
  | a + 1, b, r => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [cost, it, cost_add a b]; omega

theorem it_rg : ∀ (n k : Nat) (r : List Bool), Rg (cfg (k + 2 * n, r)) (cfg (k, it n r)) (8 * cost n r)
  | 0, k, r => ReachGe.refl _ _
  | n + 1, k, r => by
    have h := trip_rg r true (rep (k + 2 * n) [true] blank)
    have := h.trans trans (it_rg n k (rw_ r))
    refine ReachGe.mono trans this ?_
    simp only [cost]; omega

/-- `w` is made of `n` words that a trip passes -/
def Ps (w : List Bool) (n : Nat) : Prop := ∀ x, rw_ (w ++ x) = w ++ rw_ x ∧ toks (w ++ x) = n + toks x

theorem Ps.nil : Ps [] 0 := fun x => ⟨rfl, by simp⟩

theorem Ps.append {v w : List Bool} {m n : Nat} (hv : Ps v m) (hw : Ps w n) : Ps (v ++ w) (m + n) := by
  intro x
  rw [List.append_assoc, (hv _).1, (hw _).1, (hv _).2, (hw _).2, List.append_assoc]
  exact ⟨rfl, by omega⟩

theorem Ps.eleven : Ps [true, true] 1 := fun x => ⟨rfl, by show toks x + 1 = _; omega⟩
theorem Ps.hundred : Ps [true, false, false] 1 := fun x => ⟨rfl, by show toks x + 1 = _; omega⟩

def ones (n : Nat) : List Bool := List.replicate n true

theorem ones_add (a b : Nat) : ones (a + b) = ones a ++ ones b := (List.replicate_append_replicate ..).symm

theorem Ps.ones : ∀ n : Nat, Ps (ones (2 * n)) n
  | 0 => Ps.nil
  | n + 1 => by
    have := Ps.eleven.append (Ps.ones n)
    rw [show 1 + n = n + 1 by omega] at this
    exact this

/-- a clean pair: an odd number of ones and two zeros -/
theorem Ps.block (n : Nat) : Ps (H41852.ones (2 * n + 1) ++ [false, false]) (n + 1) := by
  have := (Ps.ones n).append Ps.hundred
  rw [ones_add, List.append_assoc]
  exact this

theorem Ps.it {w : List Bool} {n : Nat} (h : Ps w n) : ∀ (t : Nat) (x : List Bool),
    H41852.it t (w ++ x) = w ++ H41852.it t x ∧ cost t (w ++ x) = n * t + cost t x
  | 0, x => ⟨rfl, by simp [cost]⟩
  | t + 1, x => by
    obtain ⟨h1, h2⟩ := h x
    obtain ⟨h3, h4⟩ := Ps.it h t (rw_ x)
    simp only [H41852.it, cost, h1, h2, h3, h4, Nat.mul_succ]
    exact ⟨trivial, by omega⟩

/-! ### Three trips for one clean block -/

/-- clean blocks -/
def flat : List Nat → List Bool
  | [] => []
  | b :: bs => ones b ++ (false :: false :: true :: false :: false :: flat bs)

theorem flat_append : ∀ (a b : List Nat), flat (a ++ b) = flat a ++ flat b
  | [], b => rfl
  | x :: a, b => by simp [flat, flat_append a b]

theorem block3 (n : Nat) (x : List Bool) :
    it 3 (true :: false :: false :: false :: (ones (2 * n + 1) ++ (false :: false :: true :: false :: false :: x))) =
      true :: false :: false :: (ones (2 * n + 7) ++ (false :: false :: true :: false :: false :: false :: x)) := by
  have p1 : ∀ x, rw_ (true :: false :: false :: x) = true :: false :: false :: rw_ x := fun x => rfl
  have e1 : ∀ x, rw_ (false :: x) = ones 3 ++ x := fun x => rfl
  have e2 : ∀ m x, rw_ (ones (2 * m) ++ x) = ones (2 * m) ++ rw_ x := fun m x => ((Ps.ones m) x).1
  have e3 : rw_ (true :: false :: true :: false :: false :: x) = true :: false :: false :: true :: false :: false :: false :: x := rfl
  simp only [it, p1, e1]
  rw [← List.append_assoc (ones 3), ← ones_add, show 3 + (2 * n + 1) = 2 * (n + 2) by omega, e2, e1, ← List.append_assoc, ← ones_add,
    show 2 * (n + 2) + 3 = 2 * (n + 3) + 1 by omega, ones_add, List.append_assoc]
  show true :: false :: false :: rw_ (ones (2 * (n + 3)) ++ (true :: false :: true :: false :: false :: x)) = _
  rw [e2, e3, show 2 * n + 7 = 2 * (n + 3) + 1 by omega, ones_add, List.append_assoc]
  rfl

/-- each block with the number of blocks behind it -/
def weigh : List Nat → Nat
  | [] => 0
  | b :: bs => (b + 9) * bs.length + weigh bs

/-- **The sweep**: three trips for each clean block, and every one of them has 6 ones more. -/
theorem sweep : ∀ (bs : List Nat) (x : List Bool), (∀ b ∈ bs, b % 2 = 1) →
    it (3 * bs.length) (true :: false :: false :: false :: (flat bs ++ x)) =
      true :: false :: false :: (flat (bs.map (· + 6)) ++ (false :: x)) ∧
    3 * weigh bs ≤ 2 * cost (3 * bs.length) (true :: false :: false :: false :: (flat bs ++ x))
  | [], x, _ => ⟨rfl, by simp [weigh]⟩
  | b :: bs, x, h => by
    obtain ⟨n, rfl⟩ : ∃ n, b = 2 * n + 1 := ⟨b / 2, by have := h b (by simp); omega⟩
    obtain ⟨h1, h2⟩ := sweep bs x (fun b hb => h b (by simp [hb]))
    have e : 3 * ((2 * n + 1) :: bs).length = 3 + 3 * bs.length := by simp only [List.length_cons]; omega
    have hw : flat ((2 * n + 1) :: bs) ++ x = ones (2 * n + 1) ++ (false :: false :: true :: false :: false :: (flat bs ++ x)) := by
      simp [flat]
    have hp : Ps (true :: false :: false :: (ones (2 * (n + 3) + 1) ++ [false, false])) (1 + (n + 3 + 1)) :=
      Ps.hundred.append (Ps.block (n + 3))
    have hq := hp.it (3 * bs.length) (true :: false :: false :: false :: (flat bs ++ x))
    have hr : true :: false :: false :: (ones (2 * n + 7) ++ (false :: false :: true :: false :: false :: false :: (flat bs ++ x))) =
        (true :: false :: false :: (ones (2 * (n + 3) + 1) ++ [false, false])) ++ (true :: false :: false :: false :: (flat bs ++ x)) := by
      rw [show 2 * n + 7 = 2 * (n + 3) + 1 by omega]; simp
    rw [e, hw, it_add, cost_add, block3, hr, hq.1, hq.2, h1]
    constructor
    · rw [show 2 * (n + 3) + 1 = 2 * n + 1 + 6 by omega]
      simp [flat]
    · have : (2 * n + 1 + 9) * bs.length * 3 = 2 * ((1 + (n + 3 + 1)) * (3 * bs.length)) := by
        rw [show 2 * n + 1 + 9 = 2 * (1 + (n + 3 + 1)) by omega]
        simp only [Nat.mul_assoc]; congr 2; omega
      simp only [weigh]
      omega

/-! ### Trips on pairs -/

theorem dP_cons (n z : Nat) (t : List P) : dP ((n, z) :: t) = ones n ++ (List.replicate z false ++ dP t) := rfl

theorem dP_append : ∀ a b : List P, dP (a ++ b) = dP a ++ dP b
  | [], b => rfl
  | (n, z) :: a, b => by simp [dP, dP_append a b]

theorem ones_succ (n : Nat) : ones (n + 1) = true :: ones n := rfl

theorem stop1_spec {p : P} {t r : List P} (h : stop1 p t = some r) : rw_ (dP (p :: t)) = dP r := by
  obtain ⟨n, z⟩ := p
  rw [dP_cons]
  have e0 : rw_ [] = ones 3 := rfl
  have e1 : ∀ x, rw_ (false :: x) = ones 3 ++ x := fun x => rfl
  have e2 : ∀ m x, rw_ (ones (2 * m) ++ x) = ones (2 * m) ++ rw_ x := fun m x => ((Ps.ones m) x).1
  have e4 : ∀ x, rw_ (true :: false :: false :: x) = true :: false :: false :: rw_ x := fun x => rfl
  unfold stop1 at h
  dsimp only at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [e2]
    split at h
    · simp only [Option.some.injEq] at h; subst h
      rw [dP_cons, ones_add]; simp [dP, e0]
    · cases h
    · simp only [Option.some.injEq] at h; subst h
      rename_i n' z' t'
      rw [dP_cons, dP_cons, ones_add, ones_add]
      show ones (2 * m) ++ rw_ (false :: _) = _
      rw [e1]; simp
    · simp only [Option.some.injEq] at h; subst h
      rw [dP_cons, ones_add]
      show ones (2 * m) ++ rw_ (false :: _) = _
      rw [e1]; simp
  · rw [ite_eq_right hn] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [ones_add, List.append_assoc, e2]
    have key : ∀ x y : List Bool, rw_ (true :: x) = true :: y → ∀ s : List P, dP s = ones (2 * m) ++ (true :: y) →
        ones (2 * m) ++ rw_ (ones 1 ++ x) = dP s := fun x y h s hs => by rw [hs, ← h]; rfl
    have two : ∀ s : List P, dP ((2 * m + 1, 2) :: s) = ones (2 * m) ++ (true :: false :: false :: dP s) := fun s => by
      rw [dP_cons, ones_add, List.append_assoc]; rfl
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact key _ _ rfl _ (two _)
    · cases h
    · simp only [Option.some.injEq] at h; subst h
      exact key _ _ rfl _ (two _)
    · cases h
    · simp only [Option.some.injEq] at h; subst h
      exact key _ _ rfl _ (two _)
    · simp only [Option.some.injEq] at h; subst h
      exact key _ _ rfl _ (two _)
    · cases h
    · simp only [Option.some.injEq] at h; subst h
      refine key _ _ rfl _ ((two _).trans ?_)
      rw [dP_cons, ones_add]; rfl
    · simp only [Option.some.injEq] at h; subst h
      refine key _ _ ?_ _ (two _)
      show rw_ (true :: false :: false :: false :: _) = _
      rw [e4, e1]; rfl

theorem trips_spec : ∀ (f j : Nat) (l r e : List P) (n : Nat), Ps (dP l.reverse) n → trips f j l r = some e →
    it j (dP l.reverse ++ dP r) = dP e
  | 0, _, _, _, _, _, _, h => by cases h
  | _ + 1, 0, l, r, e, n, _, h => by
    simp only [trips, List.reverseAux_eq, Option.some.injEq] at h
    subst h
    rw [dP_append]; rfl
  | f + 1, j + 1, l, [], e, n, hl, h => by
    unfold trips at h
    have := trips_spec f j l _ e n hl h
    rw [← this]
    simp only [it, (hl _).1]; rfl
  | f + 1, j + 1, l, (m, z) :: r, e, n, hl, h => by
    unfold trips at h
    split at h
    · rename_i hc
      obtain ⟨hm, rfl⟩ := hc
      obtain ⟨m, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      have hb : dP [(2 * m + 1, 2)] = ones (2 * m + 1) ++ [false, false] := by rw [dP_cons]; rfl
      have hl' : Ps (dP ((2 * m + 1, 2) :: l).reverse) (n + (m + 1)) := by
        rw [List.reverse_cons, dP_append, hb]
        exact hl.append (Ps.block m)
      have := trips_spec f (j + 1) _ _ e _ hl' h
      rw [← this, List.reverse_cons, dP_append, List.append_assoc, ← dP_append [_] r]; rfl
    · split at h
      · rename_i r' hr
        have := trips_spec f j l _ e n hl h
        rw [← this, ← stop1_spec hr]
        simp only [it, (hl _).1]
      · cases h

/-! ### The queue -/

/-- the entries of the queue, front first -/
def St'.q (s : St') : List Nat := s.front ++ s.back.reverse

/-- the entries weighted with the number of entries behind them -/
def wsum : List Nat → Nat
  | [] => 0
  | s :: l => s * l.length + wsum l

theorem wsum_snoc : ∀ (l : List Nat) (s : Nat), wsum (l ++ [s]) = wsum l + l.sum
  | [], s => by simp [wsum]
  | x :: l, s => by
    simp only [List.cons_append, wsum, wsum_snoc l s, List.length_append, List.length_cons, List.length_nil, List.sum_cons, Nat.mul_add,
      Nat.mul_one, Nat.zero_add]
    omega

structure Good (s : St') : Prop where
  hm : s.m = s.q.length
  ha : s.a = s.q.sum
  hd : s.d = wsum s.q
  ho : ∀ x ∈ s.q, x % 2 = 1 ∧ x ≤ 6 * s.t

/-- the clean blocks and the irregular part -/
def St'.rest (s : St') : List Bool := flat (s.q.map (6 * s.t - ·)) ++ dP s.e

/-- the word at the visit -/
def St'.word (s : St') : List Bool := ones s.b ++ (false :: false :: true :: false :: false :: s.rest)

theorem shrink_spec {x : Nat} : ∀ (f : Nat) {s s' : St'}, Good s → shrink x f s = some s' →
    Good s' ∧ s'.rest = s.rest ∧ s'.t = s.t ∧ s'.b = s.b ∧ s'.m ≤ x
  | 0, _, _, _, h => by cases h
  | f + 1, s, s', hs, h => by
    unfold shrink at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨hs, rfl, rfl, rfl, by assumption⟩
    · split at h
      · rename_i y back hb
        obtain ⟨hm, ha, hd, ho⟩ := hs
        have hq : s.q = (s.front ++ back.reverse) ++ [y] := by simp [St'.q, hb]
        rw [hq] at hm ha hd ho
        rw [wsum_snoc] at hd
        simp only [List.length_append, List.length_cons, List.length_nil, List.sum_append, List.sum_cons, List.sum_nil] at hm ha hd
        obtain ⟨h1, h2, h3, h4, h5⟩ := shrink_spec f (s := { s with back := back, m := s.m - 1, a := s.a - y, d := s.d - (s.a - y), e := (6 * s.t - y, 2) :: (1, 2) :: s.e })
          ⟨by simp only [St'.q, List.length_append]; omega, by simp only [St'.q, List.sum_append]; omega,
            by simp only [St'.q]; omega, fun z hz => ho z (List.mem_append_left _ hz)⟩ h
        refine ⟨h1, h2.trans ?_, h3, h4, h5⟩
        simp only [St'.rest]
        rw [hq]
        simp only [St'.q, List.map_append, flat_append, List.map_cons, List.map_nil, flat, List.append_assoc, dP_cons]
        rfl
      · cases h

theorem grow_spec : ∀ (f : Nat) {s : St'}, Good s → Good (grow f s) ∧ (grow f s).rest = s.rest ∧ (grow f s).t = s.t ∧ (grow f s).b = s.b
  | 0, _, hs => ⟨hs, rfl, rfl, rfl⟩
  | f + 1, s, hs => by
    unfold grow
    split
    · rename_i n e he
      split
      · rename_i hn
        obtain ⟨hm, ha, hd, ho⟩ := hs
        have hq : ∀ l : List Nat, s.front ++ (l ++ s.back).reverse = s.q ++ l.reverse := fun l => by simp [St'.q]
        obtain ⟨h1, h2, h3, h4⟩ := grow_spec f (s := { s with back := (6 * s.t - n) :: s.back, m := s.m + 1, a := s.a + (6 * s.t - n), d := s.d + s.a, e := e }) (by
          have hq' := hq [6 * s.t - n]
          constructor
          · simp only [St'.q]; rw [← List.singleton_append, hq']; simp; exact hm
          · simp only [St'.q]; rw [← List.singleton_append, hq']; simp; exact ha
          · simp only [St'.q]; rw [← List.singleton_append, hq']; simp only [List.reverse_singleton, wsum_snoc]; omega
          · simp only [St'.q]; rw [← List.singleton_append, hq']
            intro x hx
            simp only [List.reverse_singleton, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact ho x hx
            · omega)
        refine ⟨h1, h2.trans ?_, h3, h4⟩
        have hq' := hq [6 * s.t - n]
        simp only [St'.rest]
        rw [he]
        have : ({ s with back := (6 * s.t - n) :: s.back, m := s.m + 1, a := s.a + (6 * s.t - n), d := s.d + s.a, e := e } : St').q = s.q ++ [6 * s.t - n] := hq'
        rw [this]
        simp only [List.map_append, flat_append, List.map_cons, List.map_nil, flat, List.append_assoc, dP_cons]
        rw [show 6 * s.t - (6 * s.t - n) = n by omega]
        rfl
      · exact ⟨hs, rfl, rfl, rfl⟩
    · exact ⟨hs, rfl, rfl, rfl⟩

theorem refill_q (s : St') : (refill s).q = s.q := by
  unfold refill
  split
  · rename_i h
    simp only [St'.q, h, List.nil_append]
    rw [← List.reverse_append, List.take_append_drop]
  · rfl

theorem refill_same (s : St') : (refill s).m = s.m ∧ (refill s).a = s.a ∧ (refill s).d = s.d ∧ (refill s).t = s.t ∧ (refill s).b = s.b ∧
    (refill s).e = s.e := by
  unfold refill; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem refill_spec {s : St'} (hs : Good s) : Good (refill s) ∧ (refill s).rest = s.rest ∧ (refill s).t = s.t ∧ (refill s).b = s.b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := refill_same s
  obtain ⟨hm, ha, hd, ho⟩ := hs
  exact ⟨⟨by rw [h1, refill_q]; exact hm, by rw [h2, refill_q]; exact ha, by rw [h3, refill_q]; exact hd, by rw [h4, refill_q]; exact ho⟩,
    by simp only [St'.rest, refill_q, h4, h6], h4, h5⟩

/-- The weights of the blocks from the sums that the program keeps. -/
theorem weigh_eq (t : Nat) : ∀ l : List Nat, (∀ x ∈ l, x % 2 = 1 ∧ x ≤ 6 * t) →
    weigh (l.map (6 * t - ·)) + wsum l = (6 * t + 9) * (l.length * (l.length - 1) / 2)
  | [], _ => rfl
  | x :: l, h => by
    have ih := weigh_eq t l (fun y hy => h y (by simp [hy]))
    have hx := (h x (by simp)).2
    have e : (x :: l).length * ((x :: l).length - 1) / 2 = l.length + l.length * (l.length - 1) / 2 := by
      simp only [List.length_cons, Nat.add_sub_cancel]
      cases l.length with
      | zero => rfl
      | succ k =>
        rw [show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by rw [Nat.mul_comm (k + 1) k, ← Nat.add_mul],
          Nat.add_mul_div_left _ _ (by decide), Nat.add_sub_cancel, Nat.add_comm]
    rw [e, Nat.mul_add, ← ih]
    simp only [List.map_cons, weigh, wsum, List.length_map]
    have : (6 * t - x + 9) * l.length + x * l.length = (6 * t + 9) * l.length := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

/-! ### One visit -/

/-- the machine at the visit of the left end -/
def V (w : List Bool) : Config := ⟨blank, wd w, .A⟩

theorem visit_ones : ∀ (b n : Nat) (y : List Bool), visit n (ones b ++ (false :: false :: true :: y)) = some (n + b + 1, true :: false :: y)
  | 0, n, y => rfl
  | b + 1, n, y => by
    show visit (n + 1) (ones b ++ _) = _
    rw [visit_ones b (n + 1) y, show n + 1 + b + 1 = n + (b + 1) + 1 by omega]

theorem hundred_it (n : Nat) (x : List Bool) : ∃ y, it n (true :: false :: false :: x) = true :: false :: false :: y :=
  ⟨it n x, (Ps.hundred.it n x).1⟩

/-- From one visit to the next: `N` trips on the word behind the first block, and at the end 100 becomes 11. -/
theorem visit_rg {b : Nat} (hb : b % 2 = 1) {x z : List Bool}
    (h : it ((b + 1) / 2 + 1) (true :: false :: false :: false :: x) = true :: false :: false :: z) :
    Rg (V (ones b ++ (false :: false :: true :: false :: false :: x))) (V (true :: true :: z))
      (8 * cost ((b + 1) / 2) (true :: false :: false :: false :: x)) := by
  have h1 := visit_step (ones b ++ (false :: false :: true :: false :: false :: x)) 0
  rw [visit_ones] at h1
  obtain ⟨c, h1, rfl⟩ := h1
  have h2 := it_rg ((b + 1) / 2) 0 (true :: false :: false :: false :: x)
  rw [show 0 + 2 * ((b + 1) / 2) = 0 + b + 1 by omega] at h2
  obtain ⟨y, hy⟩ := hundred_it ((b + 1) / 2) (false :: x)
  rw [it_add, hy] at h
  have h3 := last_step (true :: false :: false :: y)
  have h4 : last (true :: false :: false :: y) = true :: true :: z := by
    have : true :: false :: false :: rw_ y = true :: false :: false :: z := h
    simp only [List.cons.injEq, true_and] at this
    show true :: true :: rw_ y = _
    rw [this]
  rw [hy] at h2
  rw [h4] at h3
  have := ((plus_rg h1).trans trans h2).trans trans (plus_rg h3)
  exact ReachGe.mono trans this (by omega)

/-- a trip passes clean blocks -/
theorem flat_it : ∀ (l : List Nat), (∀ b ∈ l, b % 2 = 1) → ∃ n, Ps (flat l) n
  | [], _ => ⟨0, Ps.nil⟩
  | b :: l, h => by
    obtain ⟨n, hn⟩ := flat_it l (fun b hb => h b (by simp [hb]))
    obtain ⟨m, rfl⟩ : ∃ n, b = 2 * n + 1 := ⟨b / 2, by have := h b (by simp); omega⟩
    refine ⟨m + 1 + 1 + n, ?_⟩
    have := ((Ps.block m).append Ps.hundred).append hn
    rw [show (ones (2 * m + 1) ++ [false, false] ++ [true, false, false]) ++ flat l = flat ((2 * m + 1) :: l) by simp [flat]] at this
    exact this

theorem cost_mono {a b : Nat} (h : a ≤ b) (r : List Bool) : cost a r ≤ cost b r := by
  rw [show b = a + (b - a) by omega, cost_add]; omega

theorem visit1_spec {s s' : St'} {c : Nat} (hs : Good s) (h : visit1 s = some (s', c)) :
    Good s' ∧ Rg (V s.word) (V s'.word) (12 * c) := by
  unfold visit1 at h
  dsimp only at h
  split at h
  · cases h
  rename_i hb
  split at h
  · cases h
  rename_i s1 h1
  obtain ⟨g1, r1, t1, b1, m1⟩ := shrink_spec _ hs h1
  split at h
  · rename_i e he
    have hgg : Good { s1 with t := s1.t + 1, e := e } :=
      ⟨g1.hm, g1.ha, g1.hd, fun x hx => ⟨(g1.ho x hx).1, Nat.le_trans (g1.ho x hx).2 (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩⟩
    obtain ⟨g2, r2, t2, b2⟩ := grow_spec 1000000 hgg
    obtain ⟨g3, r3, t3, b3⟩ := refill_spec g2
    generalize refill (grow 1000000 { s1 with t := s1.t + 1, e := e }) = s3 at h g3 r3 t3 b3
    split at h
    · rename_i y front hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hq3 : s3.q = y :: (front ++ s3.back.reverse) := by simp [St'.q, hf]
      obtain ⟨hm, ha, hd, ho⟩ := g3
      rw [hq3] at hm ha hd ho
      simp only [wsum, List.length_cons, List.sum_cons] at hm ha hd
      refine ⟨⟨by simp only [St'.q]; omega, by simp only [St'.q]; omega, ?_, fun x hx => ho x (List.mem_cons_of_mem _ hx)⟩, ?_⟩
      · simp only [St'.q]
        rw [hd, hm, Nat.add_sub_cancel, Nat.mul_comm y]
        omega
      · -- the word
        have hodd : ∀ b ∈ s1.q.map (6 * s1.t - ·), b % 2 = 1 := by
          intro b hb
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
          have := g1.ho x hx
          show (6 * s1.t - x) % 2 = 1
          omega
        obtain ⟨w1, w2⟩ := sweep _ (dP s1.e) hodd
        rw [List.length_map, ← g1.hm] at w1 w2
        have htr := trips_spec _ _ [] _ _ 0 Ps.nil he
        have hN : (s.b + 1) / 2 + 1 = 3 * s1.m + ((s.b + 1) / 2 + 1 - 3 * s1.m) := by omega
        have h6 : (s1.q.map (6 * s1.t - ·)).map (· + 6) = s1.q.map (6 * (s1.t + 1) - ·) := by
          rw [List.map_map]
          refine List.map_congr_left (fun x hx => ?_)
          have := (g1.ho x hx).2
          show 6 * s1.t - x + 6 = 6 * (s1.t + 1) - x
          omega
        generalize hl : s1.q.map (6 * s1.t - ·) = l at hodd w1 w2 h6
        have hl' : ∀ b ∈ l.map (· + 6), b % 2 = 1 := by
          intro b hb
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
          have := hodd x hx
          show (x + 6) % 2 = 1
          omega
        obtain ⟨n, hn⟩ := flat_it _ hl'
        have hr : s.rest = flat l ++ dP s1.e := by rw [← r1, St'.rest, hl]
        generalize hj : (s.b + 1) / 2 + 1 - 3 * s1.m = j at htr hN
        have h0 : it j (false :: dP s1.e) = dP e := by
          have a1 := (Ps.hundred.it j (false :: dP s1.e)).1
          have a2 : it j (true :: false :: false :: false :: dP s1.e) = true :: false :: false :: dP e := htr
          have a3 : true :: false :: false :: it j (false :: dP s1.e) = true :: false :: false :: dP e := a1.symm.trans a2
          simpa using a3
        have hz : s3.rest = flat (l.map (· + 6)) ++ dP e := by rw [r3, r2, St'.rest, h6]; rfl
        have hit : it ((s.b + 1) / 2 + 1) (true :: false :: false :: false :: s.rest) = true :: false :: false :: s3.rest := by
          rw [hN, it_add, hr, w1, hz, ← h0, ← (hn.it j _).1]
          exact (Ps.hundred.it j _).1
        have hv := visit_rg (by omega) hit
        have hw : true :: true :: s3.rest = ones (6 * s3.t - y + 2) ++ (false :: false :: true :: false :: false ::
            (flat ((front ++ s3.back.reverse).map (6 * s3.t - ·)) ++ dP s3.e)) := by
          rw [St'.rest, hq3, List.map_cons, flat, ones_succ, ones_succ]; simp
        rw [hw] at hv
        refine ReachGe.mono trans hv ?_
        have hc : (6 * s1.t + 9) * (s1.m * (s1.m - 1) / 2) - s1.d = weigh l := by
          have := weigh_eq s1.t s1.q g1.ho
          rw [hl, ← g1.hm, ← g1.hd] at this
          omega
        rw [hc]
        have h7 := cost_mono (a := 3 * s1.m) (b := (s.b + 1) / 2) (by omega) (true :: false :: false :: false :: s.rest)
        rw [hr] at h7 ⊢
        omega
    · cases h
  · cases h

/-! ### The whole run -/

def At (w : List Bool) (n : Nat) : Prop := Rg (blankCfg .A) (V w) n

theorem visits_spec {goal : Nat} : ∀ (f : Nat) (s : St') (n : Nat), Good s → At s.word (12 * n) → visits goal f s n = true →
    ∃ c, steps goal (blankCfg .A) = some c
  | 0, _, _, _, _, h => by cases h
  | f + 1, s, n, hs, hn, h => by
    unfold visits at h
    split at h
    · rename_i hg; exact (ReachGe.mono trans hn hg).runs trans
    · split at h
      · rename_i s' c hv
        obtain ⟨h1, h2⟩ := visit1_spec hs hv
        refine visits_spec f s' (n + c) h1 ?_ h
        rw [At, Nat.mul_add]
        exact hn.trans trans h2
      · cases h

theorem runMap_spec : ∀ (f v : Nat) (s : Nat × List Bool) (r : List Bool), runMap f v s = some r → Rg (cfg s) (cfg (0, r)) 0
  | 0, _, _, _, h => by cases h
  | f + 1, v, s, r, h => by
    unfold runMap at h
    have hl := lands s
    split at h
    · cases h
    · rename_i r' e
      rw [e] at hl
      obtain ⟨c, h1, rfl⟩ := hl
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact plus_rg h1
      · exact (plus_rg h1).trans trans (runMap_spec f _ _ _ h)
    · rename_i s' _ e
      rw [e] at hl
      obtain ⟨c, h1, rfl⟩ := hl
      exact (plus_rg h1).trans trans (runMap_spec f _ _ _ h)

theorem start_spec (b : Nat) (e : List P) : Good (start b e) ∧ (start b e).word = dP ((b, 2) :: (1, 2) :: e) := by
  have h0 : Good ⟨b, [], [], 0, 0, 0, 10000, e⟩ := ⟨rfl, rfl, rfl, by simp [St'.q]⟩
  obtain ⟨g1, r1, t1, b1⟩ := grow_spec 1000000 h0
  obtain ⟨g2, r2, t2, b2⟩ := refill_spec g1
  refine ⟨g2, ?_⟩
  show ones (start b e).b ++ _ = _
  unfold start
  rw [b2, b1, r2, r1]
  rfl

/-- If the program says so, the machine makes `goal` steps from blank tape without a halt. -/
theorem check_spec {goal v fuel : Nat} (h : check goal v fuel = true) : ∃ c, steps goal (blankCfg .A) = some c := by
  unfold check at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · rename_i b e _
      split at h
      · rename_i hw
        obtain ⟨g, w⟩ := start_spec b e
        refine visits_spec _ _ 0 g ?_ h
        rw [w, ← hw]
        have h1 : Rg (blankCfg .A) (cfg (3, [])) 0 := ⟨3, Nat.zero_le _, start3⟩
        exact (h1.trans trans (runMap_spec _ _ _ _ hr)).trans trans (plus_rg (last_step r))
      · cases h
    · cases h

end H41852
