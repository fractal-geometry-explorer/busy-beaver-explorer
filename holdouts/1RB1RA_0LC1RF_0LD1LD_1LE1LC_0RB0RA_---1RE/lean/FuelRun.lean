import JumpIff
import TM.RLE

/-!
# 1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE: many visits at once, proved

The block-list rule `sweep` (`Macro.lean`) changes three numbers a visit, so long stretches can be made in one move. The list
is kept as runs of equal blocks, `(value, count)`, with natural numbers of any size, in one of three states (`Sim`):

* `E z B e L`: the fuel `z` is even, the target is the even block `e`, `B` holds the odd blocks between them (nearest the
  target first) and `L` the blocks beyond the target. The target eats its neighbour `x`: `k` visits take `k` from `x`, add
  `4 k` to `e` and take `2 k` from `z` (`bites`); whole runs of equal blocks go at once (`eats`), and so do the visits at the
  front (`fronts`). When the fuel is used up it becomes the next block (`pop`).
* `O z L`: the fuel is odd and drains its neighbour (`drains`).
* `S z B L`: the fuel is even and the scan for the target is at `L`.

Every move has a lower bound on its steps: a visit with target `e` takes more than `e` steps. `run_sound`: the number
returned by `run` is a number of steps made without a halt.
-/

namespace H41677

open TM

/-! ## One visit, with a bound on its steps -/

theorem Reach.ge {a b : Config} (h : Reach a b) : ReachGe trans a b 1 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by omega, hn⟩

/-- The turn at a target `e` with a block that is not empty behind it takes more than `e` steps. -/
theorem fill_ge {x e : Nat} {ns os r : List Nat} (h : casc ((e + 1) :: x :: ns) os = some r) :
    ReachGe trans (PD ((x + 1) :: ns) e os) (V r) (e + 1) := by
  have h1 : ReachGe trans (PD ((x + 1) :: ns) e os) (PA ((e + 1) :: x :: ns) os) (e + 1) := by
    refine ⟨e + 2 + 1, by omega, ?_⟩
    show steps (e + 2 + 1) ⟨ones (x + 1) (cons false (enc ns)), cons false (ones e (cons false (enc os))), .D⟩ =
      some ⟨ones (e + 1) (cons false (ones x (cons false (enc ns)))), cons false (enc os), .A⟩
    have h0 : steps 2 ⟨ones (x + 1) (cons false (enc ns)), cons false (ones e (cons false (enc os))), .D⟩ =
        some ⟨cons false (ones x (cons false (enc ns))), ones (e + 1) (cons false (enc os)), .A⟩ := rfl
    have h1 := crossA (e + 1) (cons false (ones x (cons false (enc ns)))) (cons false (enc os))
    exact steps_congr trans (by omega) (steps_seq trans h0 h1)
  exact (h1.trans trans (cascade os _ r h).ge).mono trans (by omega)

/-- The scan over odd blocks. -/
theorem scan_ge (ns : List Nat) : ∀ (pre os : List Nat), (∀ n ∈ pre, n % 2 = 1) →
    ReachGe trans (PC (pre ++ ns) os) (PC ns (pre.reverse ++ os)) 0
  | [], os, _ => ReachGe.refl trans _
  | n :: pre, os, h => by
    have hn := h n (List.mem_cons_self ..)
    have ih := scan_ge ns pre (n :: os) fun m hm => h m (List.mem_cons_of_mem _ hm)
    obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 1 := ⟨n / 2, by omega⟩
    have h1 : Reach (PC ((2 * b + 1) :: (pre ++ ns)) os) (PC (pre ++ ns) ((2 * b + 1) :: os)) :=
      ⟨2 * b + 1, passC_odd b (enc (pre ++ ns)) (enc os)⟩
    rw [List.reverse_cons, List.append_assoc]
    exact (h1.ge.trans trans ih).mono trans (by omega)

/-- Odd blocks of length at least 3, as they stand between the fuel and the target. -/
def Mid (pre : List Nat) : Prop := ∀ n ∈ pre, n % 2 = 1 ∧ 3 ≤ n

theorem casc_mid (l : Nat) (ls pre : List Nat) (hp : Mid pre) {z : Nat} (hz : 2 ≤ z) :
    casc (l :: ls) (pre.reverse ++ [z]) = some ((z - 2) :: (pre ++ (l + 3) :: ls)) := by
  rw [casc_pre l ls [z] pre fun n hn => (hp n hn).2]
  cases pre with
  | nil => exact casc_z _ _ _ hz
  | cons o pre =>
    have := (hp o (List.mem_cons_self ..)).2
    rw [show g l ls (o :: pre) = (o - 3) :: (pre ++ (l + 3) :: ls) from rfl, casc_z _ _ _ hz, Nat.sub_add_cancel this]
    rfl

/-- A visit with even fuel: the target takes 4 from one 1 of its neighbour. -/
theorem visit_bite {z e x : Nat} {pre ns : List Nat} (hz : 2 ≤ z) (hz2 : z % 2 = 0) (he : e % 2 = 0) (hp : Mid pre) :
    ReachGe trans (V (z :: (pre ++ e :: (x + 1) :: ns))) (V ((z - 2) :: (pre ++ (e + 4) :: x :: ns))) (e + 1) := by
  have h1 := (start_even z (pre ++ e :: (x + 1) :: ns) (by omega) hz2).ge
  have h2 := scan_ge (e :: (x + 1) :: ns) pre [z] fun n hn => (hp n hn).1
  have h3 : ReachGe trans (PC (e :: (x + 1) :: ns) (pre.reverse ++ [z])) (PD ((x + 1) :: ns) e (pre.reverse ++ [z])) 1 := by
    obtain ⟨b, rfl⟩ : ∃ b, e = 2 * b := ⟨e / 2, by omega⟩
    exact Reach.ge (passC_even b (enc ((x + 1) :: ns)) (enc (pre.reverse ++ [z])))
  have h4 := fill_ge (casc_mid (e + 1) (x :: ns) pre hp hz)
  exact (h1.trans trans (h2.trans trans (h3.trans trans h4))).mono trans (by omega)

/-- What `sweep` gives for even fuel, one visit. -/
theorem visit_fill {z e : Nat} {pre ns r : List Nat} (hz : 2 ≤ z) (hz2 : z % 2 = 0) (he : e % 2 = 0) (hp : Mid pre)
    (h : fill ns e (pre.reverse ++ [z]) = some r) : ReachGe trans (V (z :: (pre ++ e :: ns))) (V r) 1 := by
  refine (visit _ _ ?_).ge
  rw [← scan_eq e ns he pre [z] fun n hn => (hp n hn).1] at h
  simp only [sweep, show z ≠ 0 by omega, hz2, ↓reduceIte]
  exact h

theorem visit_empty {e : Nat} {pre ns r : List Nat} (he : e % 2 = 0) (hp : Mid pre)
    (h : fill ns e pre.reverse = some r) : ReachGe trans (V (0 :: (pre ++ e :: ns))) (V r) 1 := by
  refine (visit _ _ ?_).ge
  have h2 := scan_eq e ns he pre [] fun n hn => (hp n hn).1
  rw [List.append_nil, h] at h2
  exact h2

/-- The neighbour of the target is an empty block, or the target is the front block. -/
def Zero (ns ns' : List Nat) : Prop := (ns = [] ∧ ns' = []) ∨ ns = 0 :: ns'

theorem fill_zero {e : Nat} {ns ns' : List Nat} (h : Zero ns ns') (he : 2 ≤ e) (os : List Nat) :
    fill ns e os = casc ((e - 2) :: 2 :: ns') os := by
  rcases h with ⟨rfl, rfl⟩ | rfl <;> simp only [fill, show e ≠ 0 by omega, show e ≠ 1 by omega, ↓reduceIte] <;> rfl

/-- A visit with even fuel at an empty neighbour: a new target 2. -/
theorem visit_new {z e : Nat} {pre ns ns' : List Nat} (hz : 2 ≤ z) (hz2 : z % 2 = 0) (he : e % 2 = 0) (he2 : 2 ≤ e)
    (hp : Mid pre) (h : Zero ns ns') :
    ReachGe trans (V (z :: (pre ++ e :: ns))) (V ((z - 2) :: (pre ++ (e + 1) :: 2 :: ns'))) 1 := by
  refine visit_fill hz hz2 he hp ?_
  rw [fill_zero h he2, casc_mid _ _ _ hp hz, show e - 2 + 3 = e + 1 by omega]

/-- A visit with odd fuel drains its neighbour. -/
theorem visit_drain {z x : Nat} {ns : List Nat} (hz : z % 2 = 1) :
    ReachGe trans (V (z :: (x + 1) :: ns)) (V ((z + 2) :: x :: ns)) (z + 1) :=
  ((start_odd z ((x + 1) :: ns) (by omega)).ge.trans trans (fill_ge (casc_nil (z + 1) (x :: ns)))).mono trans (by omega)

/-- A visit with odd fuel at an empty neighbour: the fuel becomes even, with a target 2 beside it. -/
theorem visit_refuel {z : Nat} {ns ns' : List Nat} (hz : z % 2 = 1) (h : Zero ns ns') :
    ReachGe trans (V (z :: ns)) (V ((z - 1) :: 2 :: ns')) 1 := by
  refine (visit _ _ ?_).ge
  simp only [sweep, show z ≠ 0 by omega, show ¬ z % 2 = 0 by omega, ↓reduceIte]
  by_cases h1 : z = 1
  · subst h1; rcases h with ⟨rfl, rfl⟩ | rfl <;> rfl
  · rw [fill_zero h (by omega), casc_nil, show z - 2 + 1 = z - 1 by omega]

/-! ## Many visits -/

theorem bites {pre ns : List Nat} (hp : Mid pre) : ∀ (k z e x : Nat), z % 2 = 0 → e % 2 = 0 → 2 * k ≤ z → k ≤ x →
    ReachGe trans (V (z :: (pre ++ e :: x :: ns))) (V ((z - 2 * k) :: (pre ++ (e + 4 * k) :: (x - k) :: ns))) (k * e + k * k)
  | 0, z, e, x, _, _, _, _ => by simpa using ReachGe.refl trans _
  | k + 1, z, e, x, hz, he, h1, h2 => by
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    have a := visit_bite (ns := ns) (x := y) (by omega) hz he hp
    have b := bites (ns := ns) hp k (z - 2) (e + 4) y (by omega) (by omega) (by omega) (by omega)
    rw [show z - 2 - 2 * k = z - 2 * (k + 1) by omega, show e + 4 + 4 * k = e + 4 * (k + 1) by omega,
      show y - k = y + 1 - (k + 1) by omega] at b
    refine (a.trans trans b).mono trans ?_
    simp only [Nat.add_mul, Nat.mul_add]
    omega

theorem drains {ns : List Nat} : ∀ (k z : Nat), z % 2 = 1 →
    ReachGe trans (V (z :: k :: ns)) (V ((z + 2 * k) :: 0 :: ns)) (k * z + k * k)
  | 0, z, _ => by simpa using ReachGe.refl trans _
  | k + 1, z, hz => by
    have a := visit_drain (ns := ns) (x := k) hz
    have b := drains (ns := ns) k (z + 2) (by omega)
    rw [show z + 2 + 2 * k = z + 2 * (k + 1) by omega] at b
    refine (a.trans trans b).mono trans ?_
    simp only [Nat.add_mul, Nat.mul_add]
    omega

/-- One block eaten whole. -/
theorem eat {pre ns : List Nat} (hp : Mid pre) {z e x : Nat} (hz : z % 2 = 0) (he : e % 2 = 0) (h1 : 2 * (x + 1) ≤ z)
    (h2 : 2 ≤ e + 4 * x) :
    ReachGe trans (V (z :: (pre ++ e :: x :: ns))) (V ((z - 2 * (x + 1)) :: (pre ++ [e + 4 * x + 1]) ++ 2 :: ns))
      (x * e + x * x + 1) := by
  have a := bites (ns := ns) hp x z e x hz he (by omega) (Nat.le_refl x)
  rw [Nat.sub_self] at a
  have b := visit_new (ns := 0 :: ns) (ns' := ns) (z := z - 2 * x) (e := e + 4 * x) (pre := pre) (by omega) (by omega)
    (by omega) h2 hp (Or.inr rfl)
  rw [show z - 2 * x - 2 = z - 2 * (x + 1) by omega] at b
  have e1 : (z - 2 * (x + 1)) :: (pre ++ [e + 4 * x + 1]) ++ 2 :: ns =
      (z - 2 * (x + 1)) :: (pre ++ (e + 4 * x + 1) :: 2 :: ns) := by simp
  rw [e1]
  exact a.trans trans b

theorem mid_snoc {pre : List Nat} (hp : Mid pre) {o : Nat} (h1 : o % 2 = 1) (h2 : 3 ≤ o) : Mid (pre ++ [o]) := by
  intro n hn
  rcases List.mem_append.1 hn with h | h
  · exact hp n h
  · obtain rfl : n = o := by simpa using h
    exact ⟨h1, h2⟩

/-- A run of equal blocks, `n + 1` of them eaten whole. -/
theorem eats {ns : List Nat} (x : Nat) : ∀ (n : Nat) {pre : List Nat} (_ : Mid pre) (z e : Nat), z % 2 = 0 → e % 2 = 0 →
    2 * (x + 1) * (n + 1) ≤ z → 2 ≤ e + 4 * x →
    ReachGe trans (V (z :: (pre ++ e :: (List.replicate (n + 1) x ++ ns))))
      (V ((z - 2 * (x + 1) * (n + 1)) :: (pre ++ (e + 4 * x + 1) :: List.replicate n (4 * x + 3) ++ 2 :: ns)))
      ((n + 1) * (x * x + 1) + x * e)
  | 0, pre, hp, z, e, hz, he, h1, h2 => by
    have := eat (ns := ns) hp hz he (by omega) h2
    simp only [Nat.zero_add, Nat.mul_one, List.replicate_zero, Nat.one_mul]
    exact this.mono trans (by omega)
  | n + 1, pre, hp, z, e, hz, he, h1, h2 => by
    have hm : 2 * (x + 1) * (n + 1 + 1) = 2 * (x + 1) * (n + 1) + 2 * (x + 1) := by rw [Nat.mul_succ]
    have a := eat (ns := List.replicate (n + 1) x ++ ns) hp hz he (by omega) h2
    have b := eats (ns := ns) x n (mid_snoc hp (o := e + 4 * x + 1) (by omega) (by omega)) (z - 2 * (x + 1)) 2 (by omega) rfl
      (by omega) (by omega)
    rw [show z - 2 * (x + 1) - 2 * (x + 1) * (n + 1) = z - 2 * (x + 1) * (n + 1 + 1) by omega,
      show 2 + 4 * x + 1 = 4 * x + 3 by omega] at b
    have e1 : pre ++ [e + 4 * x + 1] ++ (4 * x + 3) :: List.replicate n (4 * x + 3) ++ 2 :: ns =
        pre ++ (e + 4 * x + 1) :: List.replicate (n + 1) (4 * x + 3) ++ 2 :: ns := by
      simp [List.replicate_succ]
    rw [e1] at b
    refine (a.trans trans b).mono trans ?_
    rw [show (n + 1 + 1) * (x * x + 1) = (n + 1) * (x * x + 1) + (x * x + 1) from Nat.succ_mul _ _]
    omega

/-- Visits at the front: `n + 1` new blocks. -/
theorem fronts : ∀ (n : Nat) {pre : List Nat} (_ : Mid pre) (z e : Nat), z % 2 = 0 → e % 2 = 0 → 2 * (n + 1) ≤ z → 2 ≤ e →
    ReachGe trans (V (z :: (pre ++ [e]))) (V ((z - 2 * (n + 1)) :: (pre ++ (e + 1) :: List.replicate n 3 ++ [2]))) (n + 1)
  | 0, pre, hp, z, e, hz, he, h1, h2 => by
    have := visit_new (ns := []) (ns' := []) (by omega) hz he h2 hp (Or.inl ⟨rfl, rfl⟩)
    simpa using this
  | n + 1, pre, hp, z, e, hz, he, h1, h2 => by
    have a := visit_new (ns := []) (ns' := []) (by omega) hz he h2 hp (Or.inl ⟨rfl, rfl⟩)
    have b := fronts n (mid_snoc hp (o := e + 1) (by omega) (by omega)) (z - 2) 2 (by omega) rfl (by omega) (by omega)
    rw [show z - 2 - 2 * (n + 1) = z - 2 * (n + 1 + 1) by omega] at b
    have e1 : pre ++ [e + 1] ++ (2 + 1) :: List.replicate n 3 ++ [2] = pre ++ (e + 1) :: List.replicate (n + 1) 3 ++ [2] := by
      simp [List.replicate_succ]
    have e2 : pre ++ (e + 1) :: [2] = pre ++ [e + 1] ++ [2] := by simp
    rw [e1] at b
    rw [e2] at a
    exact (a.trans trans b).mono trans (by omega)

/-! ## When the fuel is used up -/

theorem casc_mid0 (l : Nat) (ls pre : List Nat) (o : Nat) (hp : Mid (o :: pre)) :
    casc (l :: ls) (o :: pre).reverse = some ((o - 2) :: (pre ++ (l + 3) :: ls)) := by
  have h := casc_pre l ls [] (o :: pre) fun n hn => (hp n hn).2
  have := (hp o (List.mem_cons_self ..)).2
  rw [List.append_nil] at h
  rw [h, show g l ls (o :: pre) = (o - 3) :: (pre ++ (l + 3) :: ls) from rfl, casc_nil, show o - 3 + 1 = o - 2 by omega]

/-- A jump: the target becomes the fuel. -/
theorem pop_jump {e x : Nat} {ns : List Nat} (he : e % 2 = 0) :
    ReachGe trans (V (0 :: e :: (x + 1) :: ns)) (V ((e + 2) :: x :: ns)) 1 :=
  visit_empty (pre := []) he (by intro n hn; cases hn) rfl

theorem pop_mid {o e x : Nat} {pre ns : List Nat} (he : e % 2 = 0) (hp : Mid (o :: pre)) :
    ReachGe trans (V (0 :: (o :: pre ++ e :: (x + 1) :: ns))) (V ((o - 2) :: (pre ++ (e + 4) :: x :: ns))) 1 :=
  visit_empty he hp (casc_mid0 (e + 1) (x :: ns) pre o hp)

/-- With an empty neighbour the block next to the fuel, or the target itself, becomes the odd fuel. -/
theorem pop_new {o e : Nat} {pre mid ns ns' : List Nat} (he : e % 2 = 0) (he2 : 2 ≤ e) (hp : Mid pre) (h : Zero ns ns')
    (hm : pre ++ [e + 1] = o :: mid) :
    ReachGe trans (V (0 :: (pre ++ e :: ns))) (V ((o - 2) :: (mid ++ 2 :: ns'))) 1 := by
  refine visit_empty he hp ?_
  rw [fill_zero h he2]
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rw [List.reverse_nil, casc_nil]
    simp only [List.nil_append, show e - 2 + 1 = e + 1 - 2 by omega]
  | cons o' pre =>
    simp only [List.cons_append, List.cons.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rw [casc_mid0 _ _ _ _ hp, show e - 2 + 3 = e + 1 by omega]
    simp

/-! ## Runs of equal blocks -/

abbrev Runs := List (Nat × Nat)

/-- The blocks of a list of runs. -/
def ex : Runs → List Nat
  | [] => []
  | (v, c) :: r => List.replicate c v ++ ex r

/-- A run in front, merged with an equal one. -/
def push (v c : Nat) (r : Runs) : Runs :=
  if c = 0 then r else
  match r with
  | (w, d) :: s => if w = v then (v, c + d) :: s else (v, c) :: r
  | [] => [(v, c)]

theorem ex_push (v c : Nat) (r : Runs) : ex (push v c r) = List.replicate c v ++ ex r := by
  unfold push
  split
  · rename_i h; subst h; rfl
  · split
    · split
      · rename_i h; subst h; simp only [ex]; rw [← List.append_assoc, List.replicate_append_replicate]
      · rfl
    · rfl

/-- The runs of `B`, turned round, in front of `L`. -/
def turn : Runs → Runs → Runs
  | [], L => L
  | (v, c) :: B, L => turn B (push v c L)

theorem ex_turn : ∀ (B L : Runs), ex (turn B L) = (ex B).reverse ++ ex L
  | [], L => rfl
  | (v, c) :: B, L => by
    simp only [turn, ex, ex_turn B, ex_push, List.reverse_append, List.reverse_replicate, List.append_assoc]

/-! ## The simulator -/

inductive Sim where
  | E (z : Nat) (B : Runs) (e : Nat) (L : Runs)
  | O (z : Nat) (L : Runs)
  | S (z : Nat) (B L : Runs)

def Sim.list : Sim → List Nat
  | .E z B e L => z :: ((ex B).reverse ++ e :: ex L)
  | .O z L => z :: ex L
  | .S z B L => z :: ((ex B).reverse ++ ex L)

def Sim.Ok : Sim → Prop
  | .E z B e _ => z % 2 = 0 ∧ e % 2 = 0 ∧ Mid (ex B)
  | .O z _ => z % 2 = 1
  | .S z B _ => z % 2 = 0 ∧ Mid (ex B)

/-- At most `a * b`, by a shift. -/
def low (a b : Nat) : Nat := if a = 0 then 0 else b <<< a.log2

theorem low_le (a b : Nat) : low a b ≤ a * b := by
  unfold low
  split
  · omega
  · rename_i h
    rw [Nat.shiftLeft_eq, Nat.mul_comm b]
    exact Nat.mul_le_mul_right b (Nat.log2_self_le h)

/-- One move and a lower bound on its steps; `none` if the machine is about to halt (or the lists are out of shape). -/
def mv : Sim → Option (Sim × Nat)
  | .O z L =>
    match L with
    | [] => some (.E (z - 1) [] 2 [], 1)
    | (_, 0) :: L => some (.O z L, 0)
    | (0, c + 1) :: L => some (.E (z - 1) [] 2 ((0, c) :: L), 1)
    | (y, c + 1) :: L => some (.O (z + 2 * y) ((0, 1) :: (y, c) :: L), low y z + low y y)
  | .S z B L =>
    match L with
    | [] => none
    | (_, 0) :: L => some (.S z B L, 0)
    | (v, c + 1) :: L =>
      if v % 2 = 0 then some (.E z B v ((v, c) :: L), 0)
      else if 3 ≤ v then some (.S z (push v (c + 1) B) L, 0) else none
  | .E z B e L =>
    match L with
    | (_, 0) :: L => some (.E z B e L, 0)
    | [] =>
      if e < 2 then none else
      if z = 0 then
        match turn B [(e + 1, 1), (2, 1)] with
        | (o, c + 1) :: R => some (.O (o - 2) ((o, c) :: R), 1)
        | _ => none
      else some (.E 0 (push 3 (z / 2 - 1) (push (e + 1) 1 B)) 2 [], z / 2)
    | (x, c + 1) :: L =>
      if z = 0 then
        if x = 0 then
          if e < 2 then none else
          match turn B ((e + 1, 1) :: (2, 1) :: (0, c) :: L) with
          | (o, c + 1) :: R => some (.O (o - 2) ((o, c) :: R), 1)
          | _ => none
        else
          match B with
          | [] => some (.S (e + 2) [] ((x - 1, 1) :: (x, c) :: L), 1)
          | B =>
            match turn B ((e + 4, 1) :: (x - 1, 1) :: (x, c) :: L) with
            | (o, c + 1) :: R => if o % 2 = 1 then some (.O (o - 2) ((o, c) :: R), 1) else none
            | _ => none
      else
        let d := 2 * (x + 1)
        if z < d then
          some (.E 0 B (e + 2 * z) ((x - z / 2, 1) :: (x, c) :: L), low (z / 2) e + low (z / 2) (z / 2))
        else if x = 0 ∧ e = 0 then none
        else
          let p := d * (c + 1)
          let t := 4 * x
          if p ≤ z then some (.E (z - p) (push (t + 3) c (push (e + t + 1) 1 B)) 2 L, 0)
          else
            let n := z / d - 1
            some (.E (z - d * (n + 1)) (push (t + 3) n (push (e + t + 1) 1 B)) 2 ((x, c - n) :: L), 0)

theorem mid_reverse {l : List Nat} (h : Mid l) : Mid l.reverse := fun n hn => h n (List.mem_reverse.1 hn)

theorem mid_push {v c : Nat} {B : Runs} (h : Mid (ex B)) (h1 : v % 2 = 1) (h2 : 3 ≤ v) : Mid (ex (push v c B)) := by
  intro n hn
  rw [ex_push] at hn
  rcases List.mem_append.1 hn with hn | hn
  · obtain ⟨_, rfl⟩ := List.mem_replicate.1 hn; exact ⟨h1, h2⟩
  · exact h n hn

/-- What a move proves. -/
def Step (s s' : Sim) (n : Nat) : Prop := s'.Ok ∧ ReachGe trans (V s.list) (V s'.list) n

theorem ex_cons (v c : Nat) (L : Runs) : ex ((v, c + 1) :: L) = v :: ex ((v, c) :: L) := rfl
theorem ex_zero (v : Nat) (L : Runs) : ex ((v, 0) :: L) = ex L := rfl

theorem pop_run {B L Z : Runs} {e o c : Nat} {R : Runs} (hb : Mid (ex B)) (he : e % 2 = 0) (he2 : ¬ e < 2)
    (hz : Zero (ex L) (ex Z)) (h : turn B ((e + 1, 1) :: (2, 1) :: Z) = (o, c + 1) :: R) :
    Step (.E 0 B e L) (.O (o - 2) ((o, c) :: R)) 1 := by
  have h1 := congrArg ex h
  rw [ex_turn, ex_cons, ex_zero, ex_cons, ex_zero, ex_cons] at h1
  have hp := mid_reverse hb
  have key : ∃ mid, (ex B).reverse ++ [e + 1] = o :: mid ∧ ex ((o, c) :: R) = mid ++ 2 :: ex Z := by
    cases hq : (ex B).reverse with
    | nil => rw [hq] at h1; simp only [List.nil_append, List.cons.injEq] at h1; exact ⟨[], by simp [h1.1], by rw [← h1.2]; rfl⟩
    | cons o' pre =>
      rw [hq] at h1
      simp only [List.cons_append, List.cons.injEq] at h1
      exact ⟨pre ++ [e + 1], by simp [h1.1], by rw [← h1.2]; simp⟩
  obtain ⟨mid, k1, k2⟩ := key
  have ho : o % 2 = 1 ∧ 3 ≤ o := by
    have := mid_snoc hp (o := e + 1) (by omega) (by omega)
    rw [k1] at this
    exact this o (List.mem_cons_self ..)
  refine ⟨show (o - 2) % 2 = 1 by omega, ?_⟩
  show ReachGe trans (V (0 :: ((ex B).reverse ++ e :: ex L))) (V ((o - 2) :: ex ((o, c) :: R))) 1
  rw [k2]
  exact pop_new he (by omega) hp hz k1

theorem eat_step {z e x c n : Nat} {B L L' : Runs} (hz : z % 2 = 0) (he : e % 2 = 0) (hb : Mid (ex B)) (hx : ¬ (x = 0 ∧ e = 0))
    (hnc : n ≤ c) (hnz : 2 * (x + 1) * (n + 1) ≤ z) (hl : ex L' = ex ((x, c - n) :: L)) :
    Step (.E z B e ((x, c + 1) :: L))
      (.E (z - 2 * (x + 1) * (n + 1)) (push (4 * x + 3) n (push (e + 4 * x + 1) 1 B)) 2 L') 0 := by
  refine ⟨⟨?_, rfl, mid_push (mid_push hb (by omega) (by omega)) (by omega) (by omega)⟩, ?_⟩
  · have : 2 * (x + 1) * (n + 1) = 2 * ((x + 1) * (n + 1)) := Nat.mul_assoc _ _ _
    omega
  · have h := eats (ns := ex L') x n (mid_reverse hb) z e hz he hnz (by omega)
    have e1 : List.replicate (n + 1) x ++ ex L' = ex ((x, c + 1) :: L) := by
      rw [hl]
      simp only [ex]
      rw [← List.append_assoc, List.replicate_append_replicate, show n + 1 + (c - n) = c + 1 by omega]
    have e2 : Sim.list (.E (z - 2 * (x + 1) * (n + 1)) (push (4 * x + 3) n (push (e + 4 * x + 1) 1 B)) 2 L') =
        (z - 2 * (x + 1) * (n + 1)) ::
          ((ex B).reverse ++ (e + 4 * x + 1) :: List.replicate n (4 * x + 3) ++ 2 :: ex L') := by
      simp [Sim.list, ex_push]
    rw [e1] at h
    rw [e2]
    exact h.mono trans (Nat.zero_le _)

theorem mv_sound {s s' : Sim} {n : Nat} (H : mv s = some (s', n)) (hs : s.Ok) : Step s s' n := by
  unfold mv at H
  split at H
  · -- odd fuel
    rename_i z L
    have hz : z % 2 = 1 := hs
    have h2 : Mid [] := by intro n hn; cases hn
    split at H
    · cases H; exact ⟨⟨by omega, rfl, h2⟩, visit_refuel hz (Or.inl ⟨rfl, rfl⟩)⟩
    · cases H; exact ⟨hz, ReachGe.refl trans _⟩
    · cases H; exact ⟨⟨by omega, rfl, h2⟩, visit_refuel hz (Or.inr rfl)⟩
    · rename_i y c L _
      cases H
      exact ⟨show (z + 2 * y) % 2 = 1 by omega, (drains y z hz).mono trans (Nat.add_le_add (low_le _ _) (low_le _ _))⟩
  · -- scan
    rename_i z B L
    obtain ⟨hz, hb⟩ := hs
    split at H
    · cases H
    · cases H; exact ⟨⟨hz, hb⟩, ReachGe.refl trans _⟩
    · rename_i v c L
      split at H
      · rename_i hv; cases H; exact ⟨⟨hz, hv, hb⟩, ReachGe.refl trans _⟩
      · split at H
        · rename_i hv h3
          cases H
          refine ⟨⟨hz, mid_push hb (by omega) h3⟩, ?_⟩
          have : Sim.list (.S z (push v (c + 1) B) L) = Sim.list (.S z B ((v, c + 1) :: L)) := by
            simp only [Sim.list, ex_push, ex, List.reverse_append, List.reverse_replicate, List.append_assoc]
          rw [this]; exact ReachGe.refl trans _
        · cases H
  · -- even fuel
    rename_i z B e L
    obtain ⟨hz, he, hb⟩ := hs
    have hp := mid_reverse hb
    split at H
    · cases H; exact ⟨⟨hz, he, hb⟩, ReachGe.refl trans _⟩
    · split at H
      · cases H
      · rename_i he2
        split at H
        · rename_i hz0
          subst hz0
          split at H
          · rename_i ht
            cases H
            exact pop_run hb he he2 (Z := []) (Or.inl ⟨rfl, rfl⟩) ht
          · cases H
        · rename_i hz0
          cases H
          refine ⟨⟨rfl, rfl, mid_push (mid_push hb (by omega) (by omega)) rfl (by omega)⟩, ?_⟩
          have h := fronts (z / 2 - 1) hp z e hz he (by omega) (by omega)
          rw [show z - 2 * (z / 2 - 1 + 1) = 0 by omega, show z / 2 - 1 + 1 = z / 2 by omega] at h
          have e1 : Sim.list (.E 0 (push 3 (z / 2 - 1) (push (e + 1) 1 B)) 2 []) =
              0 :: ((ex B).reverse ++ (e + 1) :: List.replicate (z / 2 - 1) 3 ++ [2]) := by
            simp [Sim.list, ex_push, ex]
          rw [e1]; exact h
    · rename_i x c L
      split at H
      · rename_i hz0
        subst hz0
        split at H
        · rename_i hx
          subst hx
          split at H
          · cases H
          · rename_i he2
            split at H
            · rename_i ht
              cases H
              exact pop_run hb he he2 (Z := (0, c) :: L) (Or.inr rfl) ht
            · cases H
        · rename_i hx
          obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
          split at H
          · cases H
            exact ⟨⟨by omega, hb⟩, pop_jump he⟩
          · split at H
            · rename_i o c' R ht
              split at H
              · rename_i ho
                cases H
                have h1 := congrArg ex ht
                rw [ex_turn, ex_cons, ex_zero, ex_cons, ex_zero, ex_cons] at h1
                cases hq : (ex B).reverse with
                | nil =>
                  rw [hq] at h1
                  simp only [List.nil_append, List.cons.injEq] at h1
                  omega
                | cons o' pre =>
                  rw [hq] at h1 hp
                  simp only [List.cons_append, List.cons.injEq] at h1
                  obtain ⟨rfl, h1⟩ := h1
                  have := hp o' (List.mem_cons_self ..)
                  refine ⟨show (o' - 2) % 2 = 1 by omega, ?_⟩
                  show ReachGe trans (V (0 :: ((ex B).reverse ++ e :: ex _))) (V ((o' - 2) :: ex ((o', c') :: R))) 1
                  rw [hq, ← h1]
                  exact pop_mid he hp
              · cases H
            · cases H
      · rename_i hz0
        dsimp only at H
        split at H
        · rename_i hzx
          cases H
          refine ⟨⟨rfl, by omega, hb⟩, ?_⟩
          have h := bites (ns := ex ((x, c) :: L)) hp (z / 2) z e x hz he (by omega) (by omega)
          rw [show z - 2 * (z / 2) = 0 by omega, show e + 4 * (z / 2) = e + 2 * z by omega] at h
          exact h.mono trans (Nat.add_le_add (low_le _ _) (low_le _ _))
        · rename_i hzx
          split at H
          · cases H
          · rename_i hx
            split at H
            · rename_i hpz
              cases H
              exact eat_step hz he hb hx (Nat.le_refl c) hpz (by rw [Nat.sub_self]; rfl)
            · rename_i hpz
              cases H
              have hd : 1 ≤ z / (2 * (x + 1)) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
              refine eat_step hz he hb hx ?_ ?_ rfl
              · have : z / (2 * (x + 1)) < c + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; omega)
                omega
              · rw [Nat.mul_comm]
                exact (Nat.le_div_iff_mul_le (by omega)).1 (by omega)

/-- `fuel` moves; returns the lower bound on the steps made. -/
def run : Nat → Sim → Nat → Nat
  | 0, _, T => T
  | fuel + 1, s, T =>
    match mv s with
    | none => T
    | some (s', n) => run fuel s' (if n = 0 then T else T + n)

theorem run_sound (c : Config) : ∀ (fuel : Nat) (s : Sim) (T : Nat), s.Ok → ReachGe trans c (V s.list) T →
    ∃ d, steps (run fuel s T) c = some d
  | 0, _, _, _, h => h.runs trans
  | fuel + 1, s, T, hs, h => by
    unfold run
    split
    · exact h.runs trans
    · rename_i s' n e
      obtain ⟨h1, h2⟩ := mv_sound e hs
      have h3 := h.trans trans h2
      apply run_sound c fuel s' _ h1
      split
      · exact h3.mono trans (by omega)
      · exact h3

/-- What the simulator counts from the list `[1]`, which the machine reaches after one step. -/
def count (fuel : Nat) : Nat := run fuel (.O 1 []) 0

theorem count_sound (fuel : Nat) {N : Nat} (H : N ≤ count fuel) : ∃ c, steps N init = some c := by
  obtain ⟨n, _, h⟩ := orbit_reach 0 [1] rfl
  obtain ⟨c, hc⟩ := run_sound init fuel (.O 1 []) 0 rfl ⟨n, by omega, h⟩
  have e : count fuel = N + (count fuel - N) := by omega
  unfold count at e
  rw [e] at hc
  exact steps_le trans hc

end H41677
