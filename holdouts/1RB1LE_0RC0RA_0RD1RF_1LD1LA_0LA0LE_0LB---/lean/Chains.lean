import Rows
import RowOk

/-!
# Chains that read many letters: rows as numbers

`Rd a u o b`: the chain `a` reads the bits `u`, writes `o` and becomes `b`.  `RC r c`: the row `r`, two numbers, stands for the chain `c` of
counters.  Then the reading, joining and cutting of rows (`read_rd`, `cat_rc`, `cut_rc`, `pop_rc`) and what a list of elements does
(`feedC_rd`).
-/

namespace H103399.Fast

open TM
open RowFast (Row lets lets_add Rep pol)

/-! ## Letters as numbers -/

/-- The letters in a list of bits, if it is a list of letters: how many, and the number. -/
def parse : List Bool → Option (Nat × Nat)
  | [] => some (0, 0)
  | false :: false :: false :: false :: t => (parse t).map fun a => (a.1 + 1, 2 * a.2)
  | true :: false :: true :: false :: true :: false :: true :: true :: t => (parse t).map fun a => (a.1 + 1, 2 * a.2 + 1)
  | _ => none

/-- The bits of `len` letters. -/
def text : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, v => if v % 2 = 1 then true :: false :: true :: false :: true :: false :: true :: true :: text n (v / 2)
      else false :: false :: false :: false :: text n (v / 2)

/-! ## Rows -/

def r0 : Row := ⟨0, 0⟩

/-- Two rows, `a` reads first. -/
@[inline] def cat (a b : Row) : Row := if a.n = 0 then b else if b.n = 0 then a else ⟨a.n + b.n, a.P <<< b.n ^^^ b.P⟩

/-- The front of a row with size at least `want`, and the rest. -/
def cut (g : Row) (want : Nat) : Row × Row :=
  if g.n ≤ want + 64 then (g, r0) else
  let q := RowFast.low g.P (g.n - want + 1)
  if q = 0 then (g, r0) else
  let s := q.log2
  (⟨g.n - s, g.P >>> s⟩, ⟨s, RowFast.low g.P s⟩)

/-- The first counter and the rest. -/
@[inline] def pop (g : Row) : Nat × Row :=
  let s := g.P.log2
  (g.n - 1 - s, ⟨s, RowFast.low g.P s⟩)

def unrow : Nat → Row → List Nat
  | 0, _ => []
  | f + 1, r => if r.n = 0 then [] else let a := pop r; a.1 :: unrow f a.2

def ofList (l : List Nat) : Row := ⟨RowLaw.size l, RowFast.pol l⟩

/-- Is it a counter? -/
def isCtr : X → Option Nat
  | ⟨.F a, d, [true], false⟩ => if a % 3 = 0 ∧ d = -2 - 2 * (a / 3 : Nat) then some (a / 3) else none
  | _ => none

/-- The counters at the front. -/
def front : List X → List Nat × List X
  | [] => ([], [])
  | x :: t => match isCtr x with
    | some k => let a := front t; (k :: a.1, a.2)
    | none => ([], x :: t)

/-- The counters at the end. -/
def back : List X → List X × List Nat
  | [] => ([], [])
  | x :: t =>
    let a := back t
    match a.1, isCtr x with
    | [], some k => ([], k :: a.2)
    | m, _ => (x :: m, a.2)

/-- A chain reads bits, one element after the other. -/
def feedC (f : Nat) : List X → List Bool → Option (List Bool × List X)
  | [], u => some (u, [])
  | x :: c, u => match u with
    | [] => some ([], x :: c)
    | u => match feedX f x u with
      | .ok o a => (feedC f c o).map fun b => (b.1, a ++ b.2)
      | _ => none

/-! ## What a chain does -/

/-- The chain `a` reads `u`, writes `o` and becomes `b`. -/
def Rd (a : List X) (u o : List Bool) (b : List X) : Prop := ∀ R W, COut b R W → COut a (app u R) (app o W)

theorem Rd.refl (a : List X) : Rd a [] [] a := fun _ _ h => h
theorem Rd.nil (u : List Bool) : Rd [] u u [] := by rintro R W rfl; rfl
theorem Rd.seq {a b c : List X} {u o u' o' : List Bool} (h : Rd a u o b) (h' : Rd b u' o' c) : Rd a (u ++ u') (o ++ o') c := by
  intro R W k; rw [← app_app, ← app_app]; exact h _ _ (h' _ _ k)
theorem Rd.par {a a' b b' : List X} {u v o : List Bool} (h : Rd a u v a') (h' : Rd b v o b') : Rd (a ++ b) u o (a' ++ b') := by
  intro R W k; obtain ⟨V, k1, k2⟩ := k.append; exact (h _ _ k1).join (h' _ _ k2)

theorem feedC_rd {f : Nat} : ∀ {c : List X} {u o : List Bool} {c' : List X}, feedC f c u = some (o, c') → Rd c u o c' := by
  intro c
  induction c with
  | nil => intro u o c' h; simp only [feedC, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Rd.nil _
  | cons x c ih =>
    intro u o c' h
    unfold feedC at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Rd.refl _
    · split at h
      · rename_i v a hx
        cases hc : feedC f c v with
        | none => rw [hc] at h; cases h
        | some b =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have k := feed_ok f x u
          rw [hx] at k
          have : Rd [x] u v a := fun R W h => ⟨_, k R W h, rfl⟩
          exact this.par (ih hc)
      · cases h

/-! ## Letters -/

theorem text_eq (n v : Nat) : text n v = (lets n v).flatMap bits := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have h1 : v.testBit 0 = decide (v % 2 = 1) := by simp [Nat.testBit_zero]
    simp only [text, lets, List.flatMap_cons, ih, h1, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    split <;> rename_i h <;> simp [h, bits]

theorem text_join {a b x y : Nat} (h : x < 2 ^ a) : text (a + b) (x ^^^ y <<< a) = text a x ++ text b y := by
  simp only [text_eq, RowFast.lets_join h, List.flatMap_append]

theorem text_cut (a b x : Nat) : text (a + b) x = text a (RowFast.low x a) ++ text b (x >>> a) := by
  simp only [text_eq, lets_add, RowFast.lets_low, List.flatMap_append]

theorem parse_ok {u : List Bool} {m v : Nat} (h : parse u = some (m, v)) : v < 2 ^ m ∧ u = text m v := by
  fun_induction parse u generalizing m v with
  | case1 => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp, rfl⟩
  | case2 t ih =>
    cases hp : parse t with
    | none => rw [hp] at h; cases h
    | some a =>
      rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := ih hp
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      simp only [text, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← this.2]; rfl
  | case3 t ih =>
    cases hp : parse t with
    | none => rw [hp] at h; cases h
    | some a =>
      rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := ih hp
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      simp only [text, show (2 * a.2 + 1) % 2 = 1 by omega, show (2 * a.2 + 1) / 2 = a.2 by omega, ← this.2]; rfl
  | case4 => cases h

/-! ## Rows -/

/-- The row `r` stands for the counters `c`. -/
def RC (r : Row) (c : List X) : Prop := ∃ xs, Rep xs r ∧ c = xs.map ctr

theorem r0_rc : RC r0 [] := ⟨[], ⟨rfl, rfl⟩, rfl⟩

theorem ofList_rc (l : List Nat) : RC (ofList l) (l.map ctr) := ⟨l, ⟨rfl, rfl⟩, rfl⟩

theorem RC.lt {r : Row} {c : List X} : RC r c → r.P < 2 ^ r.n := fun ⟨xs, h, _⟩ => by rw [← h.1, ← h.2]; exact RowFast.pol_lt xs

theorem RC.empty {r : Row} {c : List X} (hr : RC r c) (h : r.n = 0) : c = [] := by
  obtain ⟨xs, ⟨h1, _⟩, rfl⟩ := hr
  cases xs with
  | nil => rfl
  | cons a xs => simp only [RowLaw.size] at h1; omega

/-- **A row reads letters.** -/
theorem read_rd {r : Row} {c : List X} {len inp : Nat} (hr : RC r c) (hi : inp < 2 ^ len) : ∃ c', RC (RowFast.read r len inp).2 c' ∧
    (RowFast.read r len inp).1 < 2 ^ len ∧ Rd c (text len inp) (text len (RowFast.read r len inp).1) c' := by
  obtain ⟨xs, hx, rfl⟩ := hr
  obtain ⟨h1, h2, h3⟩ := RowFast.read_ok (r := r) hi xs hx
  refine ⟨_, ⟨_, h3, rfl⟩, h1, fun R W h => ?_⟩
  have := rows_ok (lets len inp) xs R W h
  rwa [text_eq, text_eq, ← h2]

theorem size_append (a b : List Nat) : RowLaw.size (a ++ b) = RowLaw.size a + RowLaw.size b := by
  induction a with
  | nil => simp [RowLaw.size]
  | cons x a ih => simp only [List.cons_append, RowLaw.size, ih]; omega

theorem pol_append (a b : List Nat) : pol (a ++ b) = pol a <<< RowLaw.size b ^^^ pol b := by
  induction a with
  | nil => simp [pol]
  | cons x a ih => simp only [List.cons_append, pol, ih, size_append, RowFast.shl_xor, ← Nat.shiftLeft_add, Nat.xor_assoc]

theorem join_rc {a b : Row} {c d : List X} (h : RC a c) (k : RC b d) : RC ⟨a.n + b.n, a.P <<< b.n ^^^ b.P⟩ (c ++ d) := by
  obtain ⟨xs, ⟨h1, h2⟩, rfl⟩ := h
  obtain ⟨ys, ⟨k1, k2⟩, rfl⟩ := k
  exact ⟨xs ++ ys, ⟨by rw [size_append, h1, k1], by rw [pol_append, h2, k1, k2]⟩, by simp⟩

theorem cat_rc {a b : Row} {c d : List X} (h : RC a c) (k : RC b d) : RC (cat a b) (c ++ d) := by
  unfold cat
  split
  · rename_i e; rw [h.empty e]; exact k
  · split
    · rename_i e; rw [k.empty e, List.append_nil]; exact h
    · exact join_rc h k

/-- A row can be cut at every bit that is set. -/
theorem split_rc {r : Row} {c : List X} {s : Nat} (h : RC r c) (hs : r.P.testBit s = true) :
    ∃ a b, RC ⟨r.n - s, r.P >>> s⟩ a ∧ RC ⟨s, RowFast.low r.P s⟩ b ∧ c = a ++ b ∧ s < r.n := by
  obtain ⟨xs, ⟨h1, h2⟩, rfl⟩ := h
  have key : ∀ xs : List Nat, (pol xs).testBit s = true → ∃ a b, xs = a ++ b ∧ RowLaw.size b = s ∧ s < RowLaw.size xs := by
    intro xs
    induction xs with
    | nil => intro h; simp [pol] at h
    | cons x xs ih =>
      intro h
      by_cases e : RowLaw.size xs = s
      · exact ⟨[x], xs, rfl, e, by simp only [RowLaw.size]; omega⟩
      · have : (pol xs).testBit s = true := by
          simp only [pol, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
          simpa [e] using h
        obtain ⟨a, b, rfl, k1, k2⟩ := ih this
        exact ⟨x :: a, b, rfl, k1, by simp only [RowLaw.size]; omega⟩
  obtain ⟨a, b, rfl, k1, k2⟩ := key xs (by rw [h2]; exact hs)
  have hb := RowFast.pol_lt b
  rw [k1] at hb
  rw [pol_append, k1] at h2
  refine ⟨_, _, ⟨a, ⟨?_, ?_⟩, rfl⟩, ⟨b, ⟨k1, ?_⟩, rfl⟩, by simp, by omega⟩
  · simp only; rw [size_append] at h1; omega
  · simp only; rw [← h2, RowFast.shr_xor, Nat.shiftLeft_shiftRight, Nat.shiftRight_eq_zero _ _ hb, Nat.xor_zero]
  · simp only
    rw [← h2, Nat.xor_comm, RowFast.low_xor_shl hb]

theorem testBit_log2 {q : Nat} (h : q ≠ 0) : q.testBit q.log2 = true := by
  have h1 := Nat.log2_self_le h
  have h2 : q < 2 ^ (q.log2 + 1) := Nat.lt_log2_self
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have : q / 2 ^ q.log2 = 1 := by
    apply Nat.div_eq_of_lt_le <;> rw [Nat.pow_succ] at h2 <;> omega
  simp [this]

theorem cut_rc {g : Row} {c : List X} (want : Nat) (h : RC g c) :
    ∃ a b, RC (cut g want).1 a ∧ RC (cut g want).2 b ∧ c = a ++ b := by
  unfold cut
  simp only
  split
  · exact ⟨c, [], h, r0_rc, by simp⟩
  · split
    · exact ⟨c, [], h, r0_rc, by simp⟩
    · rename_i hq
      have := testBit_log2 hq
      rw [RowFast.testBit_low] at this
      simp only [Bool.and_eq_true] at this
      obtain ⟨a, b, h1, h2, h3, _⟩ := split_rc h this.2
      exact ⟨a, b, h1, h2, h3⟩

/-- A row that is one bit is one counter. -/
theorem single_rc {n : Nat} {a : List X} (h : RC ⟨n, 1⟩ a) : a = [ctr (n - 1)] ∧ n ≠ 0 := by
  obtain ⟨xs, ⟨h1, h2⟩, rfl⟩ := h
  simp only at h1 h2
  cases xs with
  | nil => simp [pol] at h2
  | cons x t =>
    have : t = [] := by
      cases t with
      | nil => rfl
      | cons y t =>
        have h0 : (pol (x :: y :: t)).testBit (RowLaw.size (y :: t)) = true := by
          simp only [pol, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
          have : (1 <<< RowLaw.size t ^^^ pol t).testBit (RowLaw.size (y :: t)) = false := by
            have := RowFast.pol_lt (y :: t)
            simp only [pol] at this
            exact Nat.testBit_lt_two_pow this
          rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at this
          rw [this]; simp
        rw [h2, show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow] at h0
        have h0 := of_decide_eq_true h0
        simp only [RowLaw.size] at h0; omega
    subst this
    simp only [RowLaw.size] at h1
    refine ⟨?_, by omega⟩
    simp only [List.map_cons, List.map_nil]; congr 2; omega

theorem RC.pos {r : Row} {c : List X} (h : RC r c) (hn : r.n ≠ 0) : r.P ≠ 0 := by
  obtain ⟨xs, ⟨h1, h2⟩, rfl⟩ := h
  cases xs with
  | nil => exact absurd h1.symm hn
  | cons x t =>
    intro h0
    have := RowFast.testBit_pol (x :: t) (RowLaw.size t)
    rw [h2, h0] at this
    simp [RowLaw.poly, RowLaw.poly_high t _ (Nat.le_refl _)] at this

theorem pop_rc {g : Row} {c : List X} (h : RC g c) (hn : g.n ≠ 0) : ∃ b, RC (pop g).2 b ∧ c = ctr (pop g).1 :: b := by
  have hp := h.pos hn
  obtain ⟨a, b, h1, h2, h3, h4⟩ := split_rc h (testBit_log2 hp)
  have : g.P >>> g.P.log2 = 1 := by
    have k1 := Nat.log2_self_le hp
    have k2 : g.P < 2 ^ (g.P.log2 + 1) := Nat.lt_log2_self
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt_le <;> rw [Nat.pow_succ] at k2 <;> omega
  rw [this] at h1
  refine ⟨b, h2, ?_⟩
  rw [h3, (single_rc h1).1]
  simp only [pop, List.cons_append, List.nil_append]; congr 2; omega

theorem unrow_rc (f : Nat) : ∀ {g : Row} {c : List X}, RC g c → g.n ≤ f → (unrow f g).map ctr = c := by
  induction f with
  | zero => intro g c h hn; rw [h.empty (by omega)]; rfl
  | succ f ih =>
    intro g c h hn
    unfold unrow
    split
    · rename_i e; rw [h.empty e]; rfl
    · rename_i e
      obtain ⟨b, h1, rfl⟩ := pop_rc h e
      have : (pop g).2.n ≤ f := by
        have : g.P.log2 < g.n := (Nat.log2_lt (h.pos e)).2 h.lt
        simp only [pop]; omega
      simp only [List.map_cons, ih h1 this]

/-! ## Counters in a list -/

theorem isCtr_ok {x : X} {k : Nat} (h : isCtr x = some k) : x = ctr k := by
  unfold isCtr at h
  split at h
  · split at h
    · rename_i a d c
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨c1, rfl⟩ := c
      unfold ctr
      rw [show 3 * (a / 3) = a by omega]
    · cases h
  · cases h

theorem front_ok (l : List X) : l = (front l).1.map ctr ++ (front l).2 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    unfold front
    split
    · rename_i k hk; rw [isCtr_ok hk]; simp only [List.map_cons, List.cons_append]; rw [← ih]
    · rfl

theorem back_ok (l : List X) : l = (back l).1 ++ (back l).2.map ctr := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    unfold back
    simp only
    split
    · rename_i k h1 h2; rw [h1, List.nil_append] at ih; rw [isCtr_ok h2]; simp only [List.nil_append, List.map_cons]; rw [← ih]
    · simp only [List.cons_append]; rw [← ih]

end H103399.Fast
