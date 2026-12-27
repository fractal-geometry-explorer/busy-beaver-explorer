import Far
import TM.FallWalk

/-!
# 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: many rounds of the stack map at once

From a state `A(n)` every number of the following states is `m n' + b`, where `n'` are the digits of `n` not yet read: a round only looks
at last digits, as long as all numbers are large.  So the blocks can be kept as pairs `(m, b)` in the state of a walk (`TM/FallWalk.lean`)
on the one number `n'`; the next state `A(m n' + b)` starts afresh.
-/

set_option autoImplicit false

namespace H55875.Jump

open TM TM.MixedWalk TM.FallWalk

/-- The number `m n + b`, for the unread `n`. -/
structure L where
  m : Nat
  b : Int

/-- `x` is `m n + b`. -/
def V (l : L) (n x : Nat) : Prop := (x : Int) = l.m * n + l.b

/-- `x` is `2 m n + b`. -/
def V2 (l : L) (n x : Nat) : Prop := (x : Int) = 2 * (l.m * n) + l.b

inductive Sym where
  | start
  | A (a : L)
  | S (a : L) (cs : List L)

abbrev cap : Nat := 2 ^ 30

/-- `2 m n + b` is at least 7 for every `n ≥ 2^29`. -/
def ok (l : L) : Bool := l.m != 0 && decide (-2 ^ 29 ≤ l.b)

/-- One digit read: `m (2 n + r) + b`. -/
def rd (r : Nat) (l : L) : L := ⟨l.m, l.m * r + l.b⟩

/-- From `2 m n + b` to `m' n + b'`. -/
def full (l : L) : L := ⟨2 * l.m, l.b⟩

/-- `sweepF` on pairs; the blocks are `2 m n + b`. -/
def sweep (f t : L) : List L → Option Sym
  | [] => none
  | [c] =>
    if !ok c then none else
    if c.b % 2 = 1 then some (.A ⟨3 * (c.m + t.m) + f.m, 3 * ((c.b - 7) / 2 + 4 + t.b) + f.b + 2⟩)
    else some (.S ⟨c.m + f.m + t.m, (c.b - 4) / 2 + f.b + t.b + 2⟩ [⟨c.m + t.m, (c.b - 4) / 2 + t.b + 2⟩])
  | [c, z] =>
    if !ok c then none else
    if c.b % 2 = 1 then some (.S ⟨c.m + f.m + t.m, (c.b - 7) / 2 + f.b + t.b + 3⟩ [⟨2 * z.m + c.m + t.m, z.b + (c.b - 7) / 2 + t.b + 4⟩])
    else some (.A ⟨2 * z.m + 3 * (c.m + t.m) + f.m, z.b + 3 * ((c.b - 4) / 2 + 1 + t.b) + f.b + 6⟩)
  | c :: z :: c' :: rest =>
    if !ok c then none else
    if c.b % 2 = 1 then some (.S ⟨c.m + f.m + t.m, (c.b - 7) / 2 + f.b + t.b + 3⟩
      (⟨2 * z.m + c.m + t.m, z.b + (c.b - 7) / 2 + t.b + 4⟩ :: full c' :: rest.map full))
    else sweep ⟨f.m + 2 * z.m, f.b + z.b + 3⟩ ⟨t.m + c.m, t.b + (c.b - 4) / 2 + 1⟩ (c' :: rest)

def nxt (s : Sym) (r : Nat) : Option (Sym × Int) :=
  match s with
  | .start => if r = 1 then some (.A ⟨3, 4⟩, 0) else some (.S ⟨1, -1⟩ [⟨1, 0⟩], 0)
  | .A l => if l.m = 0 then none else some (.start, l.b)
  | .S a cs =>
    let a := rd r a
    if !ok a then none else
    if a.b % 2 = 1 then
      match cs with
      | [] => none
      | c :: rest => some (.S ⟨a.m, (a.b - 3) / 2⟩ (⟨a.m, (a.b - 1) / 2⟩ :: ⟨c.m * 2, c.m * r + c.b + 2⟩ :: rest.map fun c => full (rd r c)), 0)
    else (sweep ⟨0, 3⟩ ⟨a.m, (a.b - 4) / 2 + 1⟩ (cs.map (rd r))).map fun s => (s, 0)

def W : Walk Sym where
  bits s := match s with
    | .A _ => 0
    | _ => 1
  mul s := match s with
    | .A l => if l.m = 0 then 1 else l.m
    | _ => 1
  nxt := nxt
  need _ := cap

/-! ## The pairs follow the map -/

/-- `R` holds entry by entry. -/
inductive Each (R : L → Nat → Prop) : List L → List Nat → Prop
  | nil : Each R [] []
  | cons {l : L} {x : Nat} {ls : List L} {xs : List Nat} : R l x → Each R ls xs → Each R (l :: ls) (x :: xs)

/-- The state behind a symbolic one, with `n` unread. -/
inductive Is : Sym → Nat → State → Prop
  | start (n : Nat) : Is .start n (.A n)
  | A {l : L} {n a : Nat} : V l n a → Is (.A l) n (.A a)
  | S {l : L} {cs : List L} {n a : Nat} {xs : List Nat} : V l n a → Each (fun l x => V l n x) cs xs → Is (.S l cs) n (.S a xs)

theorem ok_ge {l : L} {n x : Nat} (h : ok l = true) (hn : 2 ^ 29 ≤ n) (hv : V2 l n x) : 7 ≤ x := by
  simp only [ok, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold V2 at hv
  have : n ≤ l.m * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
  have : (n : Int) ≤ l.m * n := by exact_mod_cast this
  omega

theorem v_full {l : L} {n x : Nat} (h : V2 l n x) : V (full l) n x := by
  unfold V2 at h; unfold V full; rw [h]; push_cast; grind

theorem v_rd {l : L} {q r x : Nat} (h : V l (2 * q + r) x) : V2 (rd r l) q x := by
  unfold V at h; unfold V2 rd; rw [h]; push_cast; grind

theorem all_full {n : Nat} {cs : List L} {xs : List Nat} (h : Each (fun l x => V2 l n x) cs xs) :
    Each (fun l x => V l n x) (cs.map full) xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (v_full h) ih

theorem all_rd {q r : Nat} {cs : List L} {xs : List Nat} (h : Each (fun l x => V l (2 * q + r) x) cs xs) :
    Each (fun l x => V2 l q x) (cs.map (rd r)) xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (v_rd h) ih

/-- Linear arithmetic on the values, with the products `m n` as atoms. -/
macro "vals" : tactic =>
  `(tactic| (simp only [V, V2, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_assoc, show ((2 : Nat) : Int) = 2 from rfl] at *; omega))

theorem sweep_ok {n : Nat} (hn : 2 ^ 29 ≤ n) : ∀ (k : Nat) (cs : List L), cs.length ≤ k → ∀ (f t : L) (xs : List Nat) (f' t' : Nat) (s : Sym), V f n f' → V t n t' →
    Each (fun l x => V2 l n x) cs xs → sweep f t cs = some s → ∃ s', sweepF f' t' xs = some s' ∧ Is s n s' := by
  intro k
  induction k with
  | zero =>
    intro cs hk f t xs f' t' s hf ht h e
    cases cs with
    | nil => simp [sweep] at e
    | cons => simp at hk
  | succ k ih =>
    intro cs hk f t xs f' t' s hf ht h e
    match cs, xs, h with
    | [], _, _ => simp [sweep] at e
    | [c], [x], .cons h1 .nil =>
      simp only [sweep] at e
      split at e
      · cases e
      next hc =>
      have h7 := ok_ge (by simpa using hc) hn h1
      split at e
      · cases e
        have hx : x % 2 = 1 := by vals
        refine ⟨_, by simp only [sweepF]; rw [ite_eq_left hx, ite_eq_left h7], .A ?_⟩
        vals
      · cases e
        have hx : ¬ x % 2 = 1 := by vals
        refine ⟨_, by simp only [sweepF]; rw [ite_eq_right hx, ite_eq_left (by omega)], .S ?_ (.cons ?_ .nil)⟩ <;> vals
    | [c, z], [x, y], .cons h1 (.cons h2 .nil) =>
      simp only [sweep] at e
      split at e
      · cases e
      next hc =>
      have h7 := ok_ge (by simpa using hc) hn h1
      split at e
      · cases e
        have hx : x % 2 = 1 := by vals
        refine ⟨_, by simp only [sweepF]; rw [ite_eq_left hx, ite_eq_left h7], .S ?_ (.cons ?_ .nil)⟩ <;> vals
      · cases e
        have hx : ¬ x % 2 = 1 := by vals
        refine ⟨_, by simp only [sweepF]; rw [ite_eq_right hx, ite_eq_left (by omega)], .A ?_⟩
        vals
    | c :: z :: c' :: rest, x :: y :: x' :: xs, .cons h1 (.cons h2 (.cons h3 h4)) =>
      simp only [sweep] at e
      split at e
      · cases e
      next hc =>
      have h7 := ok_ge (by simpa using hc) hn h1
      split at e
      · cases e
        have hx : x % 2 = 1 := by clear h4 ih; vals
        refine ⟨_, by simp only [sweepF]; rw [ite_eq_left hx, ite_eq_left h7], .S ?_ (.cons ?_ (.cons (v_full h3) (all_full h4)))⟩ <;>
          (clear h4 ih; vals)
      · have hx : ¬ x % 2 = 1 := by clear h4 ih; vals
        obtain ⟨s', e', i'⟩ := ih (c' :: rest) (by simp at hk ⊢; omega) _ _ (x' :: xs) (f' + y + 3) (t' + (x - 4) / 2 + 1) s
          (by clear h4 ih; vals) (by clear h4 ih; vals) (.cons h3 h4) e
        exact ⟨s', by simp only [sweepF]; rw [ite_eq_right hx, ite_eq_left (by omega)]; exact e', i'⟩

/-- The machine comes from `c` to the state behind `s`. -/
def P (c : Config) (s : Sym) (n : Nat) : Prop := ∃ x t d, Is s n x ∧ steps t c = some d ∧ Rel x d

theorem P.step {c : Config} {x x' : State} {t : Nat} {d : Config} (ht : steps t c = some d) (hr : Rel x d) (hx : next x = some x')
    {s : Sym} {n : Nat} (hi : Is s n x') : P c s n := by
  have h := step_rel x d hr
  rw [hx] at h
  obtain ⟨d', ⟨u, hu⟩, hr'⟩ := h
  exact ⟨x', _, d', hi, steps_seq trans ht hu, hr'⟩

theorem rule (c : Config) : FallWalk.Rule W (P c) := by
  intro s q r s' a hr hn hx hP
  obtain ⟨x, t, d, hi, ht, hd⟩ := hP
  cases hi with
  | start =>
    simp only [W, Nat.pow_one, cap] at hr hn hx ht hd ⊢
    simp only [nxt] at hx
    split at hx
    · next h1 =>
      cases hx; subst h1
      refine ⟨q, P.step ht hd (x' := .A (3 * q + 4)) ?_ (.A ?_), by omega⟩
      · simp only [next]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 2; omega
      · unfold V; push_cast; omega
    · next h1 =>
      cases hx
      have : r = 0 := by omega
      subst this
      refine ⟨q, P.step ht hd (x' := .S (q - 1) [q]) ?_ (.S ?_ (.cons ?_ .nil)), by omega⟩
      · simp only [next]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; congr 2 <;> (try congr 1) <;> omega
      · unfold V; push_cast; omega
      · unfold V; push_cast; omega
  | @A l _ a' hv =>
    simp only [W, Nat.pow_zero, nxt] at hr hn hx hv ⊢
    have : r = 0 := by omega
    subst this
    split at hx
    · cases hx
    next h0 =>
    cases hx
    rw [ite_eq_right h0]
    refine ⟨a', ⟨_, t, d, .start a', ht, hd⟩, ?_⟩
    unfold V at hv; rw [hv]; push_cast; grind
  | @S l cs _ a' xs hv hs =>
    simp only [W, Nat.pow_one, cap] at hr hn hx hv hs ⊢
    have hq : 2 ^ 29 ≤ q := by omega
    have v1 := v_rd hv
    simp only [nxt] at hx
    split at hx
    · cases hx
    next hok =>
    have h7 := ok_ge (by simpa using hok) hq v1
    split at hx
    · next hodd =>
      split at hx
      · cases hx
      next c₀ rest =>
      cases hx
      cases hs with
      | @cons _ x₀ _ xs h1 h2 =>
      have ho : a' % 2 = 1 := by unfold V2 at v1; omega
      refine ⟨q, P.step ht hd (x' := .S ((a' - 3) / 2) ((a' - 1) / 2 :: (x₀ + 2) :: xs)) ?_ (.S ?_ (.cons ?_ (.cons ?_ ?_))), by omega⟩
      · simp only [next]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ho]
      · unfold V2 at v1; unfold V; simp only; omega
      · unfold V2 at v1; unfold V; simp only; omega
      · unfold V at h1 ⊢; push_cast; rw [h1]; push_cast; grind
      · have := all_full (all_rd h2); rwa [List.map_map] at this
    · next heven =>
      simp only [Option.map_eq_some_iff] at hx
      obtain ⟨s₁, hsw, e⟩ := hx
      cases e
      have ho : ¬ a' % 2 = 1 := by unfold V2 at v1; omega
      have vs := all_rd hs
      obtain ⟨x', e', i'⟩ := sweep_ok hq _ _ (Nat.le_refl _) _ _ xs 3 ((a' - 4) / 2 + 1) _ (by unfold V; simp) (by unfold V2 at v1; unfold V; simp only; omega) vs hsw
      refine ⟨q, P.step ht hd (x' := x') ?_ i', by omega⟩
      cases xs with
      | nil => simp [sweepF] at e'
      | cons x₀ xs =>
        simp only [next]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right ho, ite_eq_left (by omega), e']

theorem mul_pos (s : Sym) : 0 < W.mul s := by
  simp only [W]; split
  · split <;> omega
  · decide

/-- The first number of the state. -/
def fst : Sym → Nat → Int
  | .start, n => n
  | .A l, n => l.m * n + l.b
  | .S l _, n => l.m * n + l.b

theorem fst_len {s : Sym} {n : Nat} {x : State} (h : Is s n x) : fst s n = x.len := by
  cases h with
  | start => rfl
  | A h => exact h.symm
  | S h _ => exact h.symm

/-- `m` rounds one by one, then jumps until `n` has more than `B` binary digits; the first number is then at least `10^e`. -/
def far (e B m f : Nat) : Bool := match run m (.A 103) with
  | some (.A a) => match FallWalk.run W B f .start a with
    | some (s, n) => decide (((10 ^ e : Nat) : Int) ≤ fst s n)
    | none => false
  | _ => false

/-- **Bounded run.** If `far e B m f` evaluates to `true`, the machine does not halt in its first `10^e` steps. -/
theorem far_sound {e B m f : Nat} (h : far e B m f = true) : ∀ t, t ≤ 10 ^ e → ∃ c, steps t init = some c := by
  unfold far at h
  split at h
  case h_2 => cases h
  next a e0 =>
  split at h
  case h_2 => cases h
  next s n hw =>
  obtain ⟨u, c, hu, hr⟩ := run_ok m (.A 103) _ (AT 103) rfl e0
  obtain ⟨⟨x, t, d, hi, ht, hd⟩, -⟩ := run_sound mul_pos (rule init) B f _ _ _ _ hw ⟨_, _, c, .start a, steps_seq trans blank_A103 hu, hr⟩
  have h2 := len_le ht hd
  have h3 := of_decide_eq_true h
  rw [fst_len hi] at h3
  exact TM.PowSieve.runs_to fun _ => ⟨t, d, Nat.le_trans (by exact_mod_cast h3) h2, ht⟩

end H55875.Jump

#print axioms H55875.Jump.far_sound
