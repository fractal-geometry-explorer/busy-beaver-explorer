import TM.Basic

/-!
# A counter whose digits are fed one by the other

A row of digits, the lowest first.  A wave of size `c` arrives at a digit `d`: with `a = d + c`,

* `a` odd: the digit becomes `a/2 + 1` and a wave goes on to the next digit;
* `a` even: the digit becomes `a/2 + 3` and the wave stops.

In both cases the next digit gets `a/2`.  Left of the last digit there are only zeros, and the first wave to arrive at
such a new digit must not have size 1: that is where the machines of this map halt.

A digit does not see what is above it.  So it can be run alone on the list of all waves it receives (`feed`), and it
gives the list of waves for the digit above.  The lowest digit receives the same wave again and again.  If a digit
receives a list that is periodic from some place on, and after some periods has the same value again, it gives such a
list too (`level`): one finite check settles the digit *for all time*.  `scan` goes through the digits like this and,
for the last few, runs the row itself (`pushes`) on the first part of the list.  `scan_sound`: the first arrivals it
returns are the first arrivals in the run, however long.

`Model` says what a Turing machine has to do for its run to follow the row; `Model.halts_iff` and `Model.lasts` are the
results: it halts iff some digit's first wave has size 1, and it runs for at least about `a²/4` steps when a computed
first arrival has size `a`.
-/

set_option autoImplicit false

namespace TM.CarryWave

/-! ## The row of digits -/

/-- One wave of size `c` on a row of digits `(d, y)`, where `y` is what the next digit has got since the last wave came
through.  The new row, and the sizes of the waves that arrive at new digits. -/
def push (c : Nat) (st : List (Nat × Nat)) : List (Nat × Nat) × List Nat :=
  match st with
  | [] =>
    if h : c % 2 = 1 then let r := push (c / 2) []; ((c / 2 + 1, 0) :: r.1, c :: r.2)
    else ([(c / 2 + 3, c / 2)], [c])
  | (d, y) :: st =>
    if (d + c) % 2 = 1 then let r := push (y + (d + c) / 2) st; (((d + c) / 2 + 1, 0) :: r.1, r.2)
    else (((d + c) / 2 + 3, y + (d + c) / 2) :: st, [])
termination_by (st.length, c)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

def pushes : List Nat → List (Nat × Nat) → List (Nat × Nat) × List Nat
  | [], st => (st, [])
  | c :: cs, st => let r := push c st; let s := pushes cs r.1; (s.1, r.2 ++ s.2)

/-- One digit alone, on a list of waves: the waves it lets through, and its state at the end. -/
def feed : Nat → Nat → List Nat → List Nat × Nat × Nat
  | d, y, [] => ([], d, y)
  | d, y, c :: cs =>
    if (d + c) % 2 = 1 then let r := feed ((d + c) / 2 + 1) 0 cs; ((y + (d + c) / 2) :: r.1, r.2)
    else feed ((d + c) / 2 + 3) (y + (d + c) / 2) cs

theorem pushes_append (a b : List Nat) : ∀ st, pushes (a ++ b) st =
    ((pushes b (pushes a st).1).1, (pushes a st).2 ++ (pushes b (pushes a st).1).2) := by
  induction a with
  | nil => intro st; simp [pushes]
  | cons c a ih => intro st; simp [pushes, ih]

theorem feed_append (a b : List Nat) : ∀ d y, feed d y (a ++ b) =
    ((feed d y a).1 ++ (feed (feed d y a).2.1 (feed d y a).2.2 b).1, (feed (feed d y a).2.1 (feed d y a).2.2 b).2) := by
  induction a with
  | nil => intro d y; simp [feed]
  | cons c a ih => intro d y; simp only [List.cons_append, feed]; split <;> simp [ih]

/-- **The lowest digit runs alone, and the others on what it lets through.** -/
theorem pushes_cons (cs : List Nat) : ∀ (d y : Nat) (st : List (Nat × Nat)), pushes cs ((d, y) :: st) =
    ((feed d y cs).2 :: (pushes (feed d y cs).1 st).1, (pushes (feed d y cs).1 st).2) := by
  induction cs with
  | nil => intro d y st; rfl
  | cons c cs ih =>
    intro d y st
    simp only [pushes, feed]
    rw [push]
    split <;> simp [ih, pushes]

theorem push_nil (c : Nat) : push c [] = ((push c [(0, 0)]).1, c :: (push c [(0, 0)]).2) := by
  have e : push c [(0, 0)] = if c % 2 = 1 then ((c / 2 + 1, 0) :: (push (c / 2) []).1, (push (c / 2) []).2)
      else ([(c / 2 + 3, c / 2)], []) := by
    conv => lhs; rw [push]
    simp only [Nat.zero_add]
  rw [e]
  conv => lhs; rw [push]
  split <;> rfl

/-- The first arrivals when a list of waves runs into an empty row. -/
def arr (cs : List Nat) : List Nat := (pushes cs []).2

theorem arr_nil : arr [] = [] := rfl

theorem arr_cons (c : Nat) (cs : List Nat) : arr (c :: cs) = c :: arr (feed 0 0 (c :: cs)).1 := by
  have h : pushes (c :: cs) [] = ((pushes (c :: cs) [(0, 0)]).1, c :: (pushes (c :: cs) [(0, 0)]).2) := by
    simp only [pushes]; rw [push_nil c]; simp
  unfold arr
  rw [h, pushes_cons]

theorem prefix_feed {a b : List Nat} (h : a <+: b) (d y : Nat) : (feed d y a).1 <+: (feed d y b).1 := by
  obtain ⟨t, rfl⟩ := h
  rw [feed_append]; exact List.prefix_append _ _

theorem prefix_pushes {a b : List Nat} (h : a <+: b) (st : List (Nat × Nat)) : (pushes a st).2 <+: (pushes b st).2 := by
  obtain ⟨t, rfl⟩ := h
  rw [pushes_append]; exact List.prefix_append _ _

/-! ## Lists that are periodic from some place on -/

/-- `P` repeated `m` times. -/
def pw (P : List Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => P ++ pw P m

theorem pw_add (P : List Nat) (a b : Nat) : pw P (a + b) = pw P a ++ pw P b := by
  induction a with
  | zero => simp [pw]
  | succ a ih => rw [Nat.succ_add]; simp [pw, ih]

theorem pw_mul (P : List Nat) (r m : Nat) : pw P (r * m) = pw (pw P r) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, Nat.add_comm, pw_add, ih]; rfl

/-- `L` is a beginning of `A P P P ...`. -/
def In (A P L : List Nat) : Prop := ∃ m, L <+: A ++ pw P m

/-- **One digit for all time.** -/
theorem level {d y d' y' t r : Nat} {A P A' P' : List Nat} (h1 : feed d y (A ++ pw P t) = (A', d', y'))
    (h2 : feed d' y' (pw P r) = (P', d', y')) (hr : 0 < r) {L : List Nat} (hL : In A P L) :
    In A' P' (feed d y L).1 := by
  obtain ⟨m, hm⟩ := hL
  refine ⟨m, ?_⟩
  have h3 : ∀ m, feed d' y' (pw (pw P r) m) = (pw P' m, d', y') := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp only [pw, feed_append, h2, ih]
  have h4 : L <+: (A ++ pw P t) ++ pw (pw P r) m := by
    refine hm.trans ?_
    obtain ⟨k, hk⟩ : ∃ k, t + r * m = m + k := ⟨t + r * m - m, by have := Nat.le_mul_of_pos_left m hr; omega⟩
    rw [List.append_assoc, ← pw_mul, ← pw_add, hk, pw_add, ← List.append_assoc]
    exact List.prefix_append _ _
  have h5 := prefix_feed h4 d y
  rw [feed_append, h1] at h5
  simp only [h3] at h5
  exact h5

/-! ## Functions to be evaluated -/

/-- `feed` with the result reversed in front of `o`. -/
def feedR (o : List Nat) (d y : Nat) : List Nat → List Nat × Nat × Nat
  | [] => (o, d, y)
  | c :: cs =>
    let a := d + c
    let j := a / 2
    if a % 2 = 1 then feedR ((y + j) :: o) (j + 1) 0 cs else feedR o (j + 3) (y + j) cs

theorem feedR_eq (cs : List Nat) : ∀ o d y, feedR o d y cs = ((feed d y cs).1.reverse ++ o, (feed d y cs).2) := by
  induction cs with
  | nil => intro o d y; simp [feedR, feed]
  | cons c cs ih => intro o d y; simp only [feedR, feed]; split <;> simp [ih]

def feedPw (o : List Nat) (d y : Nat) (P : List Nat) : Nat → List Nat × Nat × Nat
  | 0 => (o, d, y)
  | m + 1 => let r := feedR o d y P; feedPw r.1 r.2.1 r.2.2 P m

theorem feedPw_eq (P : List Nat) (m : Nat) : ∀ o d y,
    feedPw o d y P m = ((feed d y (pw P m)).1.reverse ++ o, (feed d y (pw P m)).2) := by
  induction m with
  | zero => intro o d y; simp [feedPw, feed, pw]
  | succ m ih => intro o d y; simp only [feedPw, pw, feedR_eq, ih, feed_append]; simp

/-- The next digit's list, when after `t` periods the state comes back after `r` more. -/
def lift (d y t r : Nat) (A P : List Nat) : Option (List Nat × List Nat) :=
  let a := feedR [] d y A
  let b := feedPw a.1 a.2.1 a.2.2 P t
  let c := feedPw [] b.2.1 b.2.2 P r
  if c.2 = b.2 ∧ 0 < r then some (b.1.reverse, c.1.reverse) else none

theorem lift_sound {d y t r : Nat} {A P A' P' : List Nat} (h : lift d y t r A P = some (A', P')) {L : List Nat}
    (hL : In A P L) : In A' P' (feed d y L).1 := by
  simp only [lift, feedR_eq, feedPw_eq] at h
  split at h
  · next hc =>
    obtain ⟨hc, hr⟩ := hc
    simp only [List.append_nil, List.reverse_append, List.reverse_reverse, Option.some.injEq, Prod.mk.injEq] at h hc
    refine level (t := t) (r := r) (d' := (feed d y (A ++ pw P t)).2.1) (y' := (feed d y (A ++ pw P t)).2.2) ?_ ?_ hr hL
    · rw [feed_append]; simp only [← h.1]
    · have e : (feed d y (A ++ pw P t)).2 = (feed (feed d y A).2.1 (feed d y A).2.2 (pw P t)).2 := by rw [feed_append]
      rw [e]
      exact Prod.ext h.2 hc
  · cases h

/-- `pushes` with the arrivals reversed in front of `o`. -/
def pushR (o : List Nat) (st : List (Nat × Nat)) : List Nat → List (Nat × Nat) × List Nat
  | [] => (st, o)
  | c :: cs => let r := push c st; pushR (r.2.reverseAux o) r.1 cs

theorem pushR_eq (cs : List Nat) : ∀ o st, pushR o st cs = ((pushes cs st).1, (pushes cs st).2.reverse ++ o) := by
  induction cs with
  | nil => intro o st; simp [pushR, pushes]
  | cons c cs ih => intro o st; simp only [pushR, pushes, ih]; simp [List.reverseAux_eq]

def pushPw (o : List Nat) (st : List (Nat × Nat)) (P : List Nat) : Nat → List (Nat × Nat) × List Nat
  | 0 => (st, o)
  | m + 1 => let r := pushR o st P; pushPw r.2 r.1 P m

theorem pushPw_eq (P : List Nat) (m : Nat) : ∀ o st,
    pushPw o st P m = ((pushes (pw P m) st).1, (pushes (pw P m) st).2.reverse ++ o) := by
  induction m with
  | zero => intro o st; simp [pushPw, pushes, pw]
  | succ m ih => intro o st; simp only [pushPw, pw, pushR_eq, ih, pushes_append]; simp

/-- Go through the new digits with the pairs `(t, r)`, then `M` periods on an empty row (none for `M = 0`): the
first arrivals. -/
def scan (M : Nat) : List (Nat × Nat) → List Nat → List Nat → Option (List Nat)
  | [], A, P => if M = 0 then some (A ++ P).head?.toList else let r := pushR [] [] A; some (pushPw r.2 r.1 P M).2.reverse
  | (t, r) :: ls, A, P => match (A ++ P).head? with
    | none => none
    | some h => match lift 0 0 t r A P with
      | none => none
      | some (A', P') => (scan M ls A' P').map (h :: ·)

/-- Two beginnings of the same list. -/
def Along (a b : List Nat) : Prop := a <+: b ∨ b <+: a

theorem In.head {A P : List Nat} {c h : Nat} {cs : List Nat} (hL : In A P (c :: cs)) (hh : (A ++ P).head? = some h) :
    c = h := by
  obtain ⟨m, t, hm⟩ := hL
  cases A with
  | cons a A => simp at hm hh; omega
  | nil =>
    cases P with
    | nil => simp at hh
    | cons p P => cases m with
      | zero => simp [pw] at hm
      | succ m => simp [pw] at hm hh; omega

theorem scan_sound (M : Nat) : ∀ (ls : List (Nat × Nat)) (A P W : List Nat), scan M ls A P = some W →
    ∀ L, In A P L → Along (arr L) W := by
  intro ls
  induction ls with
  | nil =>
    intro A P W h L hL
    simp only [scan] at h
    split at h
    · cases h
      cases L with
      | nil => exact Or.inl (List.nil_prefix)
      | cons c cs =>
        cases e : (A ++ P).head? with
        | none => exact Or.inr (List.nil_prefix)
        | some h => rw [arr_cons, hL.head e]; exact Or.inr ⟨_, rfl⟩
    obtain ⟨m, hm⟩ := hL
    simp only [pushR_eq, pushPw_eq, Option.some.injEq] at h
    have h1 : W = arr (A ++ pw P M) := by
      rw [← h, arr, pushes_append]; simp
    have h2 : L <+: (A ++ pw P M) ++ pw P m := by
      refine hm.trans ?_
      rw [List.append_assoc, ← pw_add, Nat.add_comm, pw_add, ← List.append_assoc]
      exact List.prefix_append _ _
    rw [h1]
    exact List.prefix_or_prefix_of_prefix (prefix_pushes h2 []) (prefix_pushes (List.prefix_append _ (pw P m)) [])
  | cons l ls ih =>
    obtain ⟨t, r⟩ := l
    intro A P W h L hL
    simp only [scan] at h
    split at h
    · cases h
    · next hd e1 =>
      split at h
      · cases h
      · next A' P' e2 =>
        cases e3 : scan M ls A' P' with
        | none => rw [e3] at h; cases h
        | some V =>
          rw [e3] at h
          simp only [Option.map, Option.some.injEq] at h
          subst h
          cases L with
          | nil => exact Or.inl (List.nil_prefix)
          | cons c cs =>
            rw [arr_cons, hL.head e1]
            have := ih A' P' V e3 _ (lift_sound e2 hL)
            rcases this with h | h
            · exact Or.inl ((List.prefix_cons_inj hd).2 (by rwa [hL.head e1] at h))
            · exact Or.inr ((List.prefix_cons_inj hd).2 (by rwa [hL.head e1] at h))

/-! ## A row that starts with some digits, and always the same wave -/

/-- The first arrivals in the first `n` rounds. -/
def arrivals (c : Nat) (st : List (Nat × Nat)) (n : Nat) : List Nat := (pushes (List.replicate n c) st).2

/-- The digits there at the start, each with its pair `(t, r)`. -/
def first : List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Option (List Nat × List Nat)
  | [], A, P => some (A, P)
  | (d, y, t, r) :: ls, A, P => match lift d y t r A P with
    | none => none
    | some (A', P') => first ls A' P'

theorem first_sound : ∀ (ls : List (Nat × Nat × Nat × Nat)) (A P A' P' : List Nat), first ls A P = some (A', P') →
    ∀ L, In A P L → ∃ L', In A' P' L' ∧ (pushes L (ls.map fun l => (l.1, l.2.1))).2 = arr L'
  | [], A, P, A', P', h, L, hL => by cases h; exact ⟨L, hL, rfl⟩
  | (d, y, t, r) :: ls, A, P, A', P', h, L, hL => by
    simp only [first] at h
    split at h
    · cases h
    · next A1 P1 e =>
      obtain ⟨L', h1, h2⟩ := first_sound ls A1 P1 A' P' h _ (lift_sound e hL)
      exact ⟨L', h1, by rw [List.map_cons, pushes_cons]; exact h2⟩

theorem in_const (c n : Nat) : In [] [c] (List.replicate n c) := by
  refine ⟨n, ?_⟩
  have : pw [c] n = List.replicate n c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, ← ih]; rfl
  simp [this]

/-- The whole computation. -/
def firstArrivals (c M : Nat) (old : List (Nat × Nat × Nat × Nat)) (new : List (Nat × Nat)) : Option (List Nat) :=
  match first old [] [c] with
  | none => none
  | some (A, P) => scan M new A P

/-- **The list that is computed and the first arrivals of the run agree as far as both go, for every length of the run.** -/
theorem firstArrivals_sound {c M : Nat} {old : List (Nat × Nat × Nat × Nat)} {new : List (Nat × Nat)} {W : List Nat}
    (h : firstArrivals c M old new = some W) (n : Nat) :
    Along (arrivals c (old.map fun l => (l.1, l.2.1)) n) W := by
  unfold firstArrivals at h
  split at h
  · cases h
  · next A P e =>
    obtain ⟨L', h1, h2⟩ := first_sound old _ _ _ _ e _ (in_const c n)
    unfold arrivals
    rw [h2]
    exact scan_sound M new A P W h L' h1

/-- A bad first arrival can only come after all of the list. -/
theorem after_all {A W : List Nat} (h : Along A W) (h1 : 1 ∉ W) (h2 : 1 ∈ A) : W <+: A := by
  rcases h with h | h
  · exact (h1 (h.subset h2)).elim
  · exact h

theorem mem_first {a : Nat} : ∀ {l : List Nat}, a ∈ l → ∃ u w, l = u ++ a :: w ∧ a ∉ u
  | b :: l, h => by
    by_cases hb : a = b
    · subst hb; exact ⟨[], l, rfl, by simp⟩
    · obtain ⟨u, w, e, hu⟩ := mem_first ((List.mem_cons.1 h).resolve_left hb)
      exact ⟨b :: u, w, by rw [e]; rfl, by simp [hb, hu]⟩

/-! ## Machines that run like this -/

section machine

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

def Reach (c c' : Cfg Q) : Prop := ∃ n, steps δ n c = some c'

variable {δ} in
theorem Reach.trans {a b c : Cfg Q} (h₁ : Reach δ a b) (h₂ : Reach δ b c) : Reach δ a c := by
  obtain ⟨n, hn⟩ := h₁; obtain ⟨m, hm⟩ := h₂; exact ⟨n + m, steps_seq δ hn hm⟩

/-- The digits of a row, with what the lowest has got on top. -/
def digits (y : Nat) : List (Nat × Nat) → List Nat
  | [] => [y]
  | (d, z) :: st => (d + y) :: digits z st

/-- What a machine has to do: `S ds` is a start of a round with the digits `ds`, `W a rs ps` a wave with `a` on the digit
it is at, the digits `rs` above and `ps` left behind. -/
structure Model (init : Cfg Q) (c : Nat) (st : List (Nat × Nat)) where
  S : List Nat → Cfg Q
  W : Nat → List Nat → List Nat → Cfg Q
  start : Reach δ init (S (digits 0 st))
  round : ∀ x rs, ∃ n, steps δ (n + 1) (S (x :: rs)) = some (W (x + c) rs [])
  odd : ∀ j y rs ps, Reach δ (W (2 * j + 3) (y :: rs) ps) (W (y + j + 1) rs ((j + 2) :: ps))
  even : ∀ j y rs ps, (∀ p ∈ ps, 2 ≤ p) →
    Reach δ (W (2 * j + 2) (y :: rs) ps) (S (ps.reverse ++ (j + 4) :: (y + j + 1) :: rs))
  nil : ∀ a ps, W a [] ps = W a [0] ps
  one : ∀ ps, (∀ p ∈ ps, 2 ≤ p) → Halts δ (W 1 [] ps)
  long : ∀ a ps, 2 ≤ a → ∃ e, steps δ ((a / 2 - 1) * (a / 2 - 1)) (W a [] ps) = some e

variable {δ} {init : Cfg Q} {c : Nat} {st : List (Nat × Nat)} (M : Model δ init c st)

/-- A wave of size `c` on its way to the row `st`. -/
def Model.at (c : Nat) (st : List (Nat × Nat)) (ps : List Nat) : Cfg Q := match st with
  | [] => M.W c [] ps
  | (d, y) :: st => M.W (d + c) (digits y st) ps

def Pos (st : List (Nat × Nat)) : Prop := ∀ p ∈ st, 1 ≤ p.1

theorem pos_cons {d y : Nat} {st : List (Nat × Nat)} (hd : 1 ≤ d) (h : Pos st) : Pos ((d, y) :: st) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hd
  · exact h p hp

theorem push_pos (st : List (Nat × Nat)) (c : Nat) (h : Pos st) : Pos (push c st).1 ∧ (push c st).1 ≠ [] := by
  fun_induction push c st with
  | case1 c hc r ih => exact ⟨pos_cons (by simp) (ih h).1, by simp⟩
  | case2 c hc => exact ⟨pos_cons (by simp) h, by simp⟩
  | case3 c d y st hc r ih => exact ⟨pos_cons (by simp) (ih fun p hp => h p (by simp [hp])).1, by simp⟩
  | case4 c d y st hc => exact ⟨pos_cons (by simp) fun p hp => h p (by simp [hp]), by simp⟩

theorem digits_add (j y : Nat) (st : List (Nat × Nat)) : ∃ z rs, digits y st = z :: rs ∧ digits (y + j) st = (z + j) :: rs := by
  cases st with
  | nil => exact ⟨y, [], rfl, rfl⟩
  | cons p st => exact ⟨p.1 + y, digits p.2 st, rfl, by simp [digits, Nat.add_assoc]⟩

/-- A wave that goes on. -/
theorem Model.on (d y c : Nat) (st : List (Nat × Nat)) (ps : List Nat) (h : (d + c) % 2 = 1) (h2 : 2 ≤ d + c) :
    Reach δ (M.W (d + c) (digits y st) ps) (M.at (y + (d + c) / 2) st (((d + c) / 2 + 1) :: ps)) := by
  obtain ⟨j, hj⟩ : ∃ j, d + c = 2 * j + 3 := ⟨(d + c) / 2 - 1, by omega⟩
  have e : (2 * j + 3) / 2 = j + 1 := by omega
  rw [hj, e]
  cases st with
  | nil => exact M.odd j y [] ps
  | cons p st =>
    have := M.odd j (p.1 + y) (digits p.2 st) ps
    rwa [show p.1 + y + j + 1 = p.1 + (y + (j + 1)) by omega] at this

theorem Model.stop (d y c : Nat) (st : List (Nat × Nat)) (ps : List Nat) (hp : ∀ p ∈ ps, 2 ≤ p) (h : (d + c) % 2 ≠ 1)
    (h2 : 2 ≤ d + c) : Reach δ (M.W (d + c) (digits y st) ps)
      (M.S (ps.reverse ++ digits 0 (((d + c) / 2 + 3, y + (d + c) / 2) :: st))) := by
  obtain ⟨j, hj⟩ : ∃ j, d + c = 2 * j + 2 := ⟨(d + c) / 2 - 1, by omega⟩
  have e : (2 * j + 2) / 2 = j + 1 := by omega
  rw [hj, e]
  obtain ⟨z, rs, h3, h4⟩ := digits_add (j + 1) y st
  have := M.even j z rs ps hp
  rw [h3]
  simp only [digits, h4]
  exact this

/-- The whole way of a wave: to every first arrival, and to the next round if none of them is 1. -/
theorem Model.wave (st : List (Nat × Nat)) (c : Nat) : ∀ ps, 1 ≤ c → Pos st → (∀ p ∈ ps, 2 ≤ p) →
    (1 ∉ (push c st).2 → Reach δ (M.at c st ps) (M.S (ps.reverse ++ digits 0 (push c st).1))) ∧
    ∀ u v w, (push c st).2 = u ++ v :: w → 1 ∉ u → ∃ ps', (∀ p ∈ ps', 2 ≤ p) ∧ Reach δ (M.at c st ps) (M.W v [] ps') := by
  have more : ∀ (n : Nat) (ps : List Nat), 2 ≤ n → (∀ p ∈ ps, 2 ≤ p) → ∀ p ∈ (n / 2 + 1) :: ps, 2 ≤ p := by
    intro n ps hn hp p h
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · exact hp p h
  fun_induction push c st with
  | case1 c hc r ih =>
    intro ps h1 hpos hp
    by_cases hc1 : c = 1
    · subst hc1
      refine ⟨fun h => absurd (List.mem_cons_self) h, ?_⟩
      intro u v w e hu
      cases u with
      | nil => cases e; exact ⟨ps, hp, 0, rfl⟩
      | cons a u => exact absurd (by rw [(List.cons.inj e).1]; exact List.mem_cons_self) hu
    · have go := M.on 0 0 c [] ps (by omega) (by omega)
      simp only [Nat.zero_add] at go
      have go' : Reach δ (M.at c [] ps) (M.at (c / 2) [] ((c / 2 + 1) :: ps)) := by
        show Reach δ (M.W c [] ps) _
        rw [M.nil]; exact go
      obtain ⟨i1, i2⟩ := ih ((c / 2 + 1) :: ps) (by omega) hpos (more c ps (by omega) hp)
      refine ⟨fun h => ?_, ?_⟩
      · have := go'.trans (i1 fun h' => h (List.mem_cons_of_mem _ h'))
        simpa [digits] using this
      · intro u v w e hu
        cases u with
        | nil => cases e; exact ⟨ps, hp, 0, rfl⟩
        | cons a u =>
          obtain ⟨ps', g1, g2⟩ := i2 u v w (List.cons.inj e).2 fun h => hu (List.mem_cons_of_mem _ h)
          exact ⟨ps', g1, go'.trans g2⟩
  | case2 c hc =>
    intro ps h1 hpos hp
    have go := M.stop 0 0 c [] ps hp (by omega) (by omega)
    simp only [Nat.zero_add] at go
    refine ⟨fun _ => ?_, ?_⟩
    · show Reach δ (M.W c [] ps) _
      rw [M.nil]; exact go
    · intro u v w e hu
      cases u with
      | nil => cases e; exact ⟨ps, hp, 0, rfl⟩
      | cons a u => simp at e
  | case3 c d y st hc r ih =>
    intro ps h1 hpos hp
    have hd : 1 ≤ d := hpos (d, y) (by simp)
    have go := M.on d y c st ps hc (by omega)
    obtain ⟨i1, i2⟩ := ih (((d + c) / 2 + 1) :: ps) (by omega) (fun p h => hpos p (by simp [h])) (more _ ps (by omega) hp)
    refine ⟨fun h => ?_, ?_⟩
    · have := go.trans (i1 h)
      rw [List.reverse_cons, List.append_assoc] at this
      exact this
    · intro u v w e hu
      obtain ⟨ps', g1, g2⟩ := i2 u v w e hu
      exact ⟨ps', g1, go.trans g2⟩
  | case4 c d y st hc =>
    intro ps h1 hpos hp
    have hd : 1 ≤ d := hpos (d, y) (by simp)
    refine ⟨fun _ => M.stop d y c st ps hp hc (by omega), ?_⟩
    intro u v w e; simp at e

theorem Model.run (hc : 1 ≤ c) (n : Nat) : ∀ st, Pos st → st ≠ [] →
    (1 ∉ (pushes (List.replicate n c) st).2 → ∃ t, n ≤ t ∧ ∃ e, steps δ t (M.S (digits 0 st)) = some e) ∧
    ∀ u v w, (pushes (List.replicate n c) st).2 = u ++ v :: w → 1 ∉ u →
      ∃ ps, (∀ p ∈ ps, 2 ≤ p) ∧ Reach δ (M.S (digits 0 st)) (M.W v [] ps) := by
  induction n with
  | zero => intro st _ _; exact ⟨fun _ => ⟨0, Nat.le_refl _, _, rfl⟩, fun u v w e => by simp [pushes] at e⟩
  | succ n ih =>
    intro st hp hne
    obtain ⟨⟨d, y⟩, st, rfl⟩ : ∃ p s, st = p :: s := by cases st with
      | nil => exact absurd rfl hne
      | cons p s => exact ⟨p, s, rfl⟩
    obtain ⟨m, hm⟩ := M.round (d + 0) (digits y st)
    obtain ⟨w1, w2⟩ := M.wave ((d, y) :: st) c [] hc hp (by simp)
    obtain ⟨q1, q2⟩ := push_pos ((d, y) :: st) c hp
    obtain ⟨i1, i2⟩ := ih _ q1 q2
    simp only [List.replicate_succ, pushes, List.reverse_nil, List.nil_append] at w1 ⊢
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := w1 fun h' => h (List.mem_append_left _ h')
      obtain ⟨t, ht, e, he⟩ := i1 fun h' => h (List.mem_append_right _ h')
      exact ⟨_, (by omega : n + 1 ≤ m + 1 + (a + t)), e, steps_seq δ hm (steps_seq δ ha he)⟩
    · intro u v w e hu
      rcases List.append_eq_append_iff.1 e with ⟨u', h1, h2⟩ | ⟨u', h1, h2⟩
      · subst h1
        obtain ⟨ps, g1, g2⟩ := i2 u' v w h2 fun h => hu (List.mem_append_right _ h)
        exact ⟨ps, g1, Reach.trans ⟨_, hm⟩ ((w1 fun h => hu (List.mem_append_left _ h)).trans g2)⟩
      · cases u' with
        | nil =>
          simp only [List.append_nil, List.nil_append] at h1 h2
          obtain ⟨ps, g1, g2⟩ := i2 [] v w (by simp [h2]) (by simp)
          exact ⟨ps, g1, Reach.trans ⟨_, hm⟩ ((w1 fun h => hu (h1 ▸ h)).trans g2)⟩
        | cons a u' =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, _⟩ := h2
          obtain ⟨ps, g1, g2⟩ := w2 u v u' h1 hu
          exact ⟨ps, g1, Reach.trans ⟨_, hm⟩ g2⟩

include M in
/-- **The machine halts iff at some digit the first wave to arrive has size 1.** -/
theorem Model.halts_iff (hc : 1 ≤ c) (hp : Pos st) (hne : st ≠ []) :
    Halts δ init ↔ ∃ n, 1 ∈ arrivals c st n := by
  obtain ⟨s, hs⟩ := M.start
  constructor
  · rintro ⟨N, e, h1, h2⟩
    refine Classical.byContradiction fun hno => ?_
    obtain ⟨t, ht, e', h3⟩ := (M.run hc (N + 1) st hp hne).1 fun h => hno ⟨_, h⟩
    have h4 := steps_seq δ hs h3
    rw [show s + t = N + ((s + t - N - 1) + 1) by omega, steps_halt δ h1 h2] at h4
    cases h4
  · rintro ⟨n, hn⟩
    obtain ⟨u, w, e, hu⟩ : ∃ u w, arrivals c st n = u ++ 1 :: w ∧ 1 ∉ u := mem_first hn
    obtain ⟨ps, g1, a, g2⟩ := (M.run hc n st hp hne).2 u 1 w e hu
    obtain ⟨k, e', h1, h2⟩ := M.one ps g1
    exact ⟨_, e', steps_seq δ hs (steps_seq δ g2 h1), h2⟩

include M in
/-- **A computed list of first arrivals without a 1 whose last entry is large: the machine runs for long.** -/
theorem Model.lasts (hc : 1 ≤ c) (hp : Pos st) (hne : st ≠ []) {W : List Nat} (hW : ∀ n, Along (arrivals c st n) W)
    (h1 : 1 ∉ W) {a : Nat} (ha : W.getLast? = some a) (h2 : 2 ≤ a) {t : Nat} (ht : t ≤ (a / 2 - 1) * (a / 2 - 1)) :
    ∃ e, steps δ t init = some e := by
  obtain ⟨s, hs⟩ := M.start
  have cut : ∀ {N : Nat} {e : Cfg Q}, steps δ N init = some e → t ≤ N → ∃ e, steps δ t init = some e := by
    intro N e h h'
    rw [show N = t + (N - t) by omega] at h
    exact steps_le δ h
  by_cases h : 1 ∈ arrivals c st t
  · obtain ⟨w, hw⟩ := after_all (hW t) h1 h
    obtain ⟨u, hu⟩ : ∃ u, W = u ++ [a] := by
      obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.1 ha
      exact ⟨u, hu⟩
    obtain ⟨ps, _, b, g⟩ := (M.run hc t st hp hne).2 u a w (by rw [← List.singleton_append, ← List.append_assoc, ← hu]; exact hw.symm)
      fun h => h1 (by rw [hu]; exact List.mem_append_left _ h)
    obtain ⟨e, he⟩ := M.long a ps h2
    exact cut (steps_seq δ hs (steps_seq δ g he)) (by omega)
  · obtain ⟨N, hN, e, he⟩ := (M.run hc t st hp hne).1 h
    exact cut (steps_seq δ hs he) (by omega)

/-- The test that is evaluated: no 1 in the computed list, and its last entry is at least `B`. -/
def far (c M : Nat) (old : List (Nat × Nat × Nat × Nat)) (new : List (Nat × Nat)) (B : Nat) : Bool :=
  match firstArrivals c M old new with
  | none => false
  | some W => match W.getLast? with
    | none => false
    | some a => decide (B ≤ a) && !W.contains 1

include M in
theorem Model.lasts_of_far (hc : 1 ≤ c) (hp : Pos st) (hne : st ≠ []) {K B : Nat} {old : List (Nat × Nat × Nat × Nat)}
    {new : List (Nat × Nat)} (hst : old.map (fun l => (l.1, l.2.1)) = st) (h : far c K old new B = true) (h2 : 2 ≤ B)
    {t : Nat} (ht : t ≤ (B / 2 - 1) * (B / 2 - 1)) : ∃ e, steps δ t init = some e := by
  unfold far at h
  split at h
  · cases h
  · next W e =>
    split at h
    · cases h
    · next a ha =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      have h3 : B / 2 - 1 ≤ a / 2 - 1 := by have := Nat.div_le_div_right (c := 2) h.1; omega
      exact M.lasts hc hp hne (fun n => hst ▸ firstArrivals_sound e n) h.2 ha (by omega)
        (Nat.le_trans ht (Nat.mul_le_mul h3 h3))

end machine

end TM.CarryWave
