import Machine

/-! # The table 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC as a stack of runs

The tape is a list of runs `(0111)^n`, each one followed by a marker, and at the right end a list of runs of `01`:

    a = (01)^7 101111        b = (01)^7 1010        c = 011011        `01` runs: (01)^y 1011 (01)^b1 1011 (01)^b2 ...

`Sk.up lv x y l`: the levels `lv` (innermost first), then `(0111)^x (01)^y 1011 (01)^b1 ...` with `l = [b1, ...]`, and the head right of it
all on blank tape in state B.  A round trip turns one `0111` into `01 01` and adds one `01` at the right end, so the `x` words are used up
one by one.  Then `rule` says what the marker behind them does: `a` and `c` let the head into the run behind the marker, whose
length becomes the new `x`, and `b` becomes `a` and sends the head back.

`Sk.dn lv k e l`: the way back.  The head goes right over the list of `01` runs in state D and halves each of them, which
makes new levels: `(01)^2` becomes `0111`, and the remainder says whether the next marker is `b` or `c`.

`rule_ok` proves every rule for all lengths and any tape left of the levels, and `not_halts_of_rules` says that the machine never halts if
the rules always have an answer.  `size_ok` says that the number of runs never goes down, so the levels cannot run out as long as the head
meets a marker `b` on its way left.  All proofs are by the kernel. -/

namespace H99408

open TM

/-! ## Runs of the machine -/

/-- `c` runs to `c'` in some number of steps. -/
def Rch (c c' : Config) : Prop := ∃ t, steps t c = some c'

/-- `c` runs to `c'` in at least one step. -/
def Adv (c c' : Config) : Prop := ∃ t, 0 < t ∧ steps t c = some c'

theorem Rch.refl (c : Config) : Rch c c := ⟨0, rfl⟩

theorem Rch.trans {a b c : Config} (h : Rch a b) (h' : Rch b c) : Rch a c := by
  obtain ⟨t, h⟩ := h; obtain ⟨u, h'⟩ := h'
  exact ⟨_, steps_seq H99408.trans h h'⟩

theorem Adv.rch {a b c : Config} (h : Adv a b) (h' : Rch b c) : Adv a c := by
  obtain ⟨t, ht, h⟩ := h; obtain ⟨u, h'⟩ := h'
  exact ⟨t + u, by omega, steps_seq H99408.trans h h'⟩

theorem Rch.adv {a b c : Config} (h : Rch a b) (h' : Adv b c) : Adv a c := by
  obtain ⟨t, h⟩ := h; obtain ⟨u, hu, h'⟩ := h'
  exact ⟨t + u, by omega, steps_seq H99408.trans h h'⟩

/-! ## The tape

The tape left of the head is read leftwards, so its words are written backwards. -/

/-- The three markers between two runs. -/
inductive Mk where
  | a | b | c
  deriving DecidableEq, Repr

/-- `T` with a marker at its right end. -/
def mark : Mk → Tape → Tape
  | .a, T => app [true, true, true, true, false, true] (rep 7 [true, false] T)
  | .b, T => app [false, true, false, true] (rep 7 [true, false] T)
  | .c, T => app [true, true, false, true, true, false] T

/-- `T (0111)^n`. -/
abbrev big (n : Nat) (T : Tape) : Tape := rep n [true, true, true, false] T

/-- The levels, innermost first, right of `T`: each is a run and the marker after it. -/
def stk (T : Tape) : List (Nat × Mk) → Tape
  | [] => T
  | (n, m) :: lv => mark m (big n (stk T lv))

/-- `T (01)^y 1011 (01)^b1 1011 (01)^b2 ...`, left of the head. -/
def lft (T : Tape) (y : Nat) : List Nat → Tape
  | [] => rep y [true, false] T
  | b :: l => lft (app [true, true, false, true] (rep y [true, false] T)) b l

/-- `(01)^y 1011 (01)^b1 1011 (01)^b2 ...`, right of the head. -/
def rgt (y : Nat) : List Nat → Tape
  | [] => rep y [false, true] blank
  | b :: l => rep y [false, true] (app [true, false, true, true] (rgt b l))

/-- A state of the model; `T` is the tape left of the levels. -/
inductive Sk where
  | up (lv : List (Nat × Mk)) (x y : Nat) (l : List Nat)
  | dn (lv : List (Nat × Mk)) (k e : Nat) (l : List Nat)

def Sk.cfg (T : Tape) : Sk → Config
  | .up lv x y l => ⟨lft (big x (stk T lv)) y l, blank, .B⟩
  | .dn lv k e l => ⟨app [true, false] (big k (stk T lv)), cons true (rgt e l), .D⟩

/-! ## The rules -/

/-- `k` more on the last number. -/
def bump (k : Nat) : List Nat → List Nat
  | [] => []
  | [b] => [b + k]
  | b :: l => b :: bump k l

/-- The first `01` run after `x` round trips: 2 more each time, and 3 if it is also the last one. -/
def first (x y : Nat) : List Nat → Nat
  | [] => y + 3 * x
  | _ :: _ => y + 2 * x

/-- **The rules.** -/
def rule : Sk → Option Sk
  | .up [] _ _ _ => none
  | .up ((n, .a) :: lv) x y l => some (.up lv n 7 ((first (x + 1) y l - 1) :: bump (x + 1) l))
  | .up ((n, .c) :: lv) x y l => some (.up lv n 1 (first x y l :: bump x l))
  | .up ((n, .b) :: lv) x y l => if 2 ≤ first x y l then some (.dn ((n, .a) :: lv) 0 (first x y l - 2) (bump x l)) else none
  | .dn lv k e (f :: l) =>
    if e % 2 = 0 then some (.dn ((k + e / 2, .c) :: lv) 0 (f - 1) l)
    else if 2 ≤ k + e / 2 ∧ 2 ≤ f then some (.dn ((k + e / 2 - 2, .b) :: lv) 0 (f - 2) l) else none
  | .dn lv k e [] =>
    if e % 2 = 1 then some (.up lv (k + e / 2 + 1) 2 [])
    else if 1 ≤ k + e / 2 then some (.up lv (k + e / 2 - 1) 3 [1]) else none

/-- No `01` run of the list is empty.  Every rule keeps this. -/
def Sk.Ok : Sk → Prop
  | .up _ _ y l => 1 ≤ y ∧ ∀ b ∈ l, 1 ≤ b
  | .dn _ _ _ l => ∀ b ∈ l, 1 ≤ b

/-! ## A round trip -/

theorem lft_succ (T : Tape) (y : Nat) (l : List Nat) : lft (app [true, false] T) y l = lft T (y + 1) l := by
  cases l <;> simp only [lft, rep_app_comm]

theorem rgt_succ (y : Nat) (l : List Nat) : rgt (y + 1) l = app [false, true] (rgt y l) := by
  cases l <;> rfl

/-- `(01)^y`, right to left. -/
theorem left_run (y : Nat) (T R : Tape) :
    Rch ⟨rep y [true, false] T, cons false R, .B⟩ ⟨T, cons false (rep y [false, true] R), .B⟩ :=
  ⟨y * 2, cross_l (u := [false]) trans (fun _ _ => rfl) y T R⟩

/-- The whole list, right to left. -/
theorem left_list : ∀ (l : List Nat) (y : Nat) (T : Tape) (_ : 1 ≤ y) (_ : ∀ b ∈ l, 1 ≤ b),
    Rch ⟨lft T y l, blank, .B⟩ ⟨T, cons false (rgt y l), .B⟩ := by
  intro l
  induction l with
  | nil =>
    intro y T _ _
    have h := left_run y T blank
    rwa [cons_false_blank] at h
  | cons b l ih =>
    intro y T hy hl
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    refine (ih b _ (hl b (by simp)) (fun c hc => hl c (by simp [hc]))).trans ?_
    refine Rch.trans (b := ⟨rep y [true, false] T, cons false (app [false, true] (app [true, false, true, true] (rgt b l))), .B⟩)
      ⟨22, rfl⟩ ?_
    have h := left_run y T (app [false, true] (app [true, false, true, true] (rgt b l)))
    rwa [rep_app_comm] at h

/-- The whole list, left to right; it ends with one more `01`. -/
theorem right_list : ∀ (l : List Nat) (y : Nat) (T : Tape) (_ : ∀ b ∈ l, 1 ≤ b),
    Rch ⟨cons true T, cons true (rgt y l), .B⟩ ⟨app [true, false] (lft (cons true T) y l), blank, .B⟩ := by
  have run : ∀ (y : Nat) (T R : Tape), Rch ⟨cons true T, cons true (rep y [false, true] R), .B⟩
      ⟨rep y [true, false] (cons true T), cons true R, .B⟩ := by
    intro y
    induction y with
    | zero => intro T R; exact Rch.refl _
    | succ y ih =>
      intro T R
      refine Rch.trans (b := ⟨cons true (cons false (cons true T)), cons true (rep y [false, true] R), .B⟩) ⟨6, rfl⟩ ?_
      have h := ih (cons false (cons true T)) R
      rwa [show cons true (cons false (cons true T)) = app [true, false] (cons true T) from rfl, rep_app_comm] at h
  have top : ∀ (y : Nat) (T : Tape), ∃ T', rep y [true, false] (cons true T) = cons true T' := by
    intro y T
    cases y with
    | zero => exact ⟨T, rfl⟩
    | succ y => exact ⟨_, rfl⟩
  intro l
  induction l with
  | nil =>
    intro y T _
    refine (run y T blank).trans ?_
    obtain ⟨T', h⟩ := top y T
    simp only [lft]
    rw [h]
    exact ⟨6, rfl⟩
  | cons b l ih =>
    intro y T hl
    have hb := hl b (by simp)
    obtain ⟨b, rfl⟩ : ∃ z, b = z + 1 := ⟨b - 1, by omega⟩
    refine (run y T _).trans ?_
    obtain ⟨T', h⟩ := top y T
    simp only [lft]
    rw [h, rgt_succ, ← lft_succ]
    exact Rch.trans (b := ⟨app [true, false] (app [true, true, false, true] (cons true T')), cons true (rgt b l), .B⟩) ⟨8, rfl⟩
      (ih b _ (fun c hc => hl c (by simp [hc])))

/-- One more `01` at the right end. -/
theorem lft_bump : ∀ (l : List Nat) (T : Tape) (y : Nat),
    app [true, false] (lft T y l) = lft T (first 1 (y + 1) l - 3) (bump 1 l) := by
  have cons : ∀ (l : List Nat) (b : Nat) (T : Tape) (y : Nat),
      app [true, false] (lft T y (b :: l)) = lft T y (bump 1 (b :: l)) := by
    intro l
    induction l with
    | nil => intro b T y; rfl
    | cons c l ih => intro b T y; exact ih c _ b
  intro l T y
  cases l with
  | nil => simp only [first, bump, lft]; rw [show y + 1 + 3 * 1 - 3 = y + 1 by omega]; rfl
  | cons b l => rw [cons l b T y]; simp only [first]; rw [show y + 1 + 2 * 1 - 3 = y by omega]

theorem bump_add (j k : Nat) : ∀ l : List Nat, bump j (bump k l) = bump (k + j) l := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => simp [bump, Nat.add_assoc]
    | cons c l => cases l <;> simp_all [bump]

theorem bump_zero : ∀ l : List Nat, bump 0 l = l := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih => cases l <;> simp_all [bump]

theorem first_bump (x k y : Nat) (l : List Nat) : first x y (bump k l) = first x y l := by
  cases l with
  | nil => rfl
  | cons b l => cases l <;> rfl

theorem first_add (x y : Nat) (l : List Nat) : first x (first 1 y l) l = first (x + 1) y l := by
  cases l <;> simp only [first] <;> omega

theorem le_first (x y : Nat) (l : List Nat) : y + 2 * x ≤ first x y l := by
  cases l <;> simp only [first] <;> omega

theorem bump_pos {k : Nat} : ∀ {l : List Nat}, (∀ b ∈ l, 1 ≤ b) → ∀ b ∈ bump k l, 1 ≤ b := by
  intro l
  induction l with
  | nil => intro h; exact h
  | cons b l ih =>
    intro h
    cases l with
    | nil => intro c hc; simp [bump] at hc; have := h b (by simp); omega
    | cons d l =>
      intro c hc
      simp only [bump, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact h c (by simp)
      · exact ih (fun c hc => h c (by simp [hc])) c hc

/-- **One round trip**: the head turns at `111` left of the list. -/
theorem trip (l : List Nat) (y : Nat) (L : Tape) (hy : 1 ≤ y) (hl : ∀ b ∈ l, 1 ≤ b) :
    Adv ⟨lft (app [true, true, true] L) y l, blank, .B⟩
      ⟨lft (app [true, false, true, false, true] L) (first 1 y l - 3) (bump 1 l), blank, .B⟩ := by
  obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  refine (left_list l _ _ hy hl).adv ?_
  rw [rgt_succ]
  have h := right_list l y (app [false, true, false, true] L) hl
  have e := lft_bump l (app [true, false, true, false, true] L) y
  rw [← e]
  exact Adv.rch ⟨14, by omega, rfl⟩ h

/-- `x` round trips use up `(0111)^x`. -/
theorem trips : ∀ (x : Nat) (l : List Nat) (y : Nat) (T : Tape) (_ : 1 ≤ y) (_ : ∀ b ∈ l, 1 ≤ b),
    Rch ⟨lft (big x T) y l, blank, .B⟩ ⟨lft T (first x y l) (bump x l), blank, .B⟩ := by
  intro x
  induction x with
  | zero =>
    intro l y T _ _
    rw [bump_zero, show first 0 y l = y by cases l <;> rfl]
    exact Rch.refl _
  | succ x ih =>
    intro l y T hy hl
    have h1 := le_first 1 y l
    obtain ⟨t, _, h⟩ := trip l y (cons false (big x T)) hy hl
    refine Rch.trans ⟨t, h⟩ ?_
    rw [show app [true, false, true, false, true] (cons false (big x T)) =
      app [true, false] (app [true, false] (app [true, false] (big x T))) from rfl, lft_succ, lft_succ, lft_succ,
      show first 1 y l - 3 + 1 + 1 + 1 = first 1 y l by omega]
    have h2 := ih (bump 1 l) (first 1 y l) T (by omega) (bump_pos hl)
    rwa [first_bump, first_add, bump_add, Nat.add_comm 1 x] at h2

/-! ## The way back -/

/-- `(01)^(2j)` becomes `(0111)^j`. -/
theorem halve (j : Nat) : ∀ (k e : Nat) (T : Tape) (l : List Nat),
    Rch ⟨app [true, false] (big k T), cons true (rgt (2 * j + e) l), .D⟩
      ⟨app [true, false] (big (k + j) T), cons true (rgt e l), .D⟩ := by
  induction j with
  | zero => intro k e T l; rw [show 2 * 0 + e = e by omega]; exact Rch.refl _
  | succ j ih =>
    intro k e T l
    rw [show 2 * (j + 1) + e = 2 * j + e + 1 + 1 by omega, rgt_succ, rgt_succ, show k + (j + 1) = k + 1 + j by omega]
    exact Rch.trans (b := ⟨app [true, false] (big (k + 1) T), cons true (rgt (2 * j + e) l), .D⟩) ⟨4, rfl⟩ (ih _ _ _ _)

/-- The depth of the stack. -/
def Sk.len : Sk → Nat
  | .up lv _ _ _ => lv.length
  | .dn lv _ _ _ => lv.length

set_option maxRecDepth 2000 in
/-- **Every rule holds**, for all lengths and any tape left of the levels.  Only a rule that shortens the stack can take no step at all. -/
theorem rule_ok (T : Tape) {s s' : Sk} (hs : s.Ok) (h : rule s = some s') :
    s'.Ok ∧ ∃ t, steps t (s.cfg T) = some (s'.cfg T) ∧ s'.len + 1 ≤ s.len + 2 * t := by
  have fin : ∀ {a b : Config} {n m : Nat}, Adv a b → m ≤ n + 1 → ∃ t, steps t a = some b ∧ m + 1 ≤ n + 2 * t := by
    intro a b n m ⟨t, ht, h⟩ hm; exact ⟨t, h, by omega⟩
  cases s with
  | up lv x y l =>
    obtain ⟨hy, hl⟩ := hs
    have hf := le_first x y l
    cases lv with
    | nil => cases h
    | cons p lv =>
      obtain ⟨n, m⟩ := p
      cases m with
      | a =>
        cases h
        have hf' := le_first (x + 1) y l
        refine ⟨⟨by omega, ?_⟩, fin (n := lv.length + 1) ?_ (by simp only [Sk.len]; omega)⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact bump_pos hl b hb
        · refine (trips x l y _ hy hl).adv ?_
          have h1 := trip (bump x l) (first x y l) (app [true, false, true] (rep 7 [true, false] (big n (stk T lv)))) (by omega)
            (bump_pos hl)
          have h2 := le_first 1 (first x y l) l
          rw [show app [true, false, true, false, true] (app [true, false, true] (rep 7 [true, false] (big n (stk T lv)))) =
            app [true, false] (app [true, false] (app [true, true, false, true] (rep 7 [true, false] (big n (stk T lv))))) from rfl,
            lft_succ, lft_succ, first_bump, bump_add,
            show first 1 (first x y l) l - 3 + 1 + 1 = first (x + 1) y l - 1 by
              rw [← show first 1 (first x y l) l = first (x + 1) y l by cases l <;> simp only [first] <;> omega]; omega] at h1
          exact h1
      | b =>
        simp only [rule] at h
        split at h
        · rename_i h2
          cases h
          refine ⟨bump_pos hl, fin (n := lv.length + 1) ?_ (by simp only [Sk.len, List.length_cons]; omega)⟩
          refine (trips x l y _ hy hl).adv ((left_list _ _ _ (by omega) (bump_pos hl)).adv ?_)
          obtain ⟨z, hz⟩ : ∃ z, first x y l = z + 2 := ⟨first x y l - 2, by omega⟩
          rw [hz, rgt_succ, rgt_succ]
          exact ⟨6, by omega, rfl⟩
        · cases h
      | c =>
        cases h
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact bump_pos hl b hb
        · obtain ⟨t, h⟩ := trips x l y (mark .c (big n (stk T lv))) hy hl
          exact ⟨t, h, by simp only [Sk.len, List.length_cons]; omega⟩
  | dn lv k e l =>
    have hh := halve (e / 2) k (e % 2) (stk T lv) l
    rw [show 2 * (e / 2) + e % 2 = e by omega] at hh
    cases l with
    | nil =>
      simp only [rule] at h
      split at h
      · rename_i h1
        cases h
        rw [h1] at hh
        refine ⟨⟨by omega, by simp⟩, fin (n := lv.length) (hh.adv ?_) (by simp only [Sk.len]; omega)⟩
        exact ⟨10, by omega, rfl⟩
      · split at h
        · rename_i h1 h2
          cases h
          rw [show e % 2 = 0 by omega] at hh
          refine ⟨⟨by omega, by simp⟩, fin (n := lv.length) (hh.adv ?_) (by simp only [Sk.len]; omega)⟩
          obtain ⟨z, hz⟩ : ∃ z, k + e / 2 = z + 1 := ⟨k + e / 2 - 1, by omega⟩
          rw [hz]
          exact ⟨42, by omega, rfl⟩
        · cases h
    | cons f l =>
      have hf : 1 ≤ f := hs f (by simp)
      have hl : ∀ b ∈ l, 1 ≤ b := fun b hb => hs b (by simp [hb])
      simp only [rule] at h
      split at h
      · rename_i h1
        cases h
        rw [h1] at hh
        refine ⟨hl, fin (n := lv.length) (hh.adv ?_) (by simp only [Sk.len, List.length_cons]; omega)⟩
        obtain ⟨z, rfl⟩ : ∃ z, f = z + 1 := ⟨f - 1, by omega⟩
        rw [show rgt 0 ((z + 1) :: l) = app [true, false, true, true] (app [false, true] (rgt z l)) by rw [← rgt_succ]; rfl]
        exact ⟨8, by omega, rfl⟩
      · split at h
        · rename_i h1 h2
          cases h
          rw [show e % 2 = 1 by omega] at hh
          refine ⟨hl, fin (n := lv.length) (hh.adv ?_) (by simp only [Sk.len, List.length_cons]; omega)⟩
          obtain ⟨z, rfl⟩ : ∃ z, f = z + 2 := ⟨f - 2, by omega⟩
          obtain ⟨u, hu⟩ : ∃ u, k + e / 2 = u + 2 := ⟨k + e / 2 - 2, by omega⟩
          rw [hu, show rgt 1 ((z + 2) :: l) =
            app [false, true, true, false, true, true] (app [false, true] (app [false, true] (rgt z l))) by
              rw [← rgt_succ, ← rgt_succ]; rfl]
          exact ⟨120, by omega, rfl⟩
        · cases h

/-! ## The size of the stack -/

theorem bump_length (k : Nat) : ∀ l : List Nat, (bump k l).length = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih => cases l <;> simp_all [bump]

/-- The number of levels and of `01` runs after a `1011` together. -/
def Sk.size : Sk → Nat
  | .up lv _ _ l => lv.length + l.length
  | .dn lv _ _ l => lv.length + l.length

/-- **The stack never gets smaller**: a rule keeps the number of runs, except that a way back can end with one more.  So the levels only
run out if the head finds no marker `b` at all on its way left. -/
theorem size_ok {s s' : Sk} (h : rule s = some s') : s'.size = s.size ∨ s'.size = s.size + 1 := by
  cases s with
  | up lv x y l =>
    cases lv with
    | nil => cases h
    | cons p lv =>
      obtain ⟨n, m⟩ := p
      cases m <;> simp only [rule] at h
      · cases h; simp only [Sk.size, List.length_cons, bump_length]; omega
      · split at h
        · cases h; exact .inl (by simp [Sk.size, bump_length])
        · cases h
      · cases h; simp only [Sk.size, List.length_cons, bump_length]; omega
  | dn lv k e l =>
    cases l with
    | nil =>
      simp only [rule] at h
      split at h
      · cases h; exact .inl rfl
      · split at h
        · cases h; exact .inr rfl
        · cases h
    | cons f l =>
      simp only [rule] at h
      split at h
      · cases h; simp only [Sk.size, List.length_cons]; omega
      · split at h
        · cases h; simp only [Sk.size, List.length_cons]; omega
        · cases h

/-! ## Many rules -/

/-- `n` rules. -/
def rules : Nat → Sk → Option Sk
  | 0, s => some s
  | n + 1, s => (rule s).bind (rules n)

theorem rules_ok (T : Tape) {n : Nat} {s s' : Sk} (hs : s.Ok) (h : rules n s = some s') :
    ∃ t, steps t (s.cfg T) = some (s'.cfg T) ∧ s'.len + n ≤ s.len + 2 * t := by
  induction n generalizing s with
  | zero => cases h; exact ⟨0, rfl, by omega⟩
  | succ n ih =>
    simp only [rules, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨ho, t, h1, ht⟩ := rule_ok T hs hd
    obtain ⟨u, h2, hu⟩ := ih ho h
    exact ⟨t + u, steps_seq trans h1 h2, by omega⟩

/-- **If the rules always have an answer, the machine never halts**, whatever stands left of the levels. -/
theorem not_halts_of_rules (T : Tape) (s : Sk) (hs : s.Ok) (h : ∀ n, rules n s ≠ none) : ¬ TM.Halts trans (s.cfg T) := by
  refine not_halts_of_forall trans (forall_of_unbounded trans (fun k => ∃ c', steps k (s.cfg T) = some c') ?_ (fun _ h => h))
  intro n
  cases hr : rules (2 * n + s.len) s with
  | none => exact absurd hr (h _)
  | some s' =>
    obtain ⟨t, h1, ht⟩ := rules_ok T hs hr
    exact ⟨t, by omega, _, h1⟩

end H99408
