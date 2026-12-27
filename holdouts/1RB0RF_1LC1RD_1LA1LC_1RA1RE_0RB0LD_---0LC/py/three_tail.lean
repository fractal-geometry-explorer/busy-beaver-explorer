/-! ### The whole machine as a map

Left of the head the tape is a list of runs of ones, nearest first, with one blank after each; past the list it is blank.
Two blanks in a row are a run of length 0. -/

/-- The left tape of a list of runs. -/
def runs : List Nat → Tape
  | [] => blank
  | k :: a => rep k [true] (cons false (runs a))

theorem runs_nil : runs [] = rep 0 [true] (cons false (runs [])) := cons_false_blank.symm

/-- The first run (0 if there is none) and the rest. -/
def pop : List Nat → Nat × List Nat
  | [] => (0, [])
  | k :: a => (k, a)

theorem runs_pop (a : List Nat) : runs a = rep (pop a).1 [true] (cons false (runs (pop a).2)) := by
  cases a with
  | nil => exact runs_nil
  | cons k a => rfl

/-- State D between moves: `last` ones left of the head, then a blank, then `a`; the tape `r` starts under the head. -/
structure Pos where
  last : Nat
  a : List Nat
  r : Tape

def Pos.cfg (s : Pos) : Config := ⟨rep s.last [true] (cons false (runs s.a)), s.r, .D⟩

/-- Turn back and eat the last run. -/
def Pos.eat1 (s : Pos) (r : Tape) : Pos := ⟨(pop s.a).1 + 2, (pop s.a).2, r⟩

/-- Turn back and eat the last two runs. -/
def Pos.eat2 (s : Pos) (r : Tape) : Pos :=
  let b := (pop s.a).2
  ⟨(pop b).1 + 2, (pop b).2, rep (pop s.a).1 [false] (rep (s.last + 3) [true] r)⟩

/-- One move: the next three cells decide. -/
def next (s : Pos) : Option Pos :=
  let r := tail (tail (tail s.r))
  match s.r 0, s.r 1, s.r 2 with
  | false, false, false => some (s.eat2 r)
  | false, false, true => some ⟨s.last + 3, s.a, r⟩
  | false, true, false => none
  | false, true, true => some (s.eat1 (rep (s.last + 2) [false] r))
  | true, false, false => some (s.eat1 (rep (s.last + 1) [false] (cons true r)))
  | true, false, true => some ⟨1, (s.last + 1) :: s.a, r⟩
  | true, true, false => some (s.eat1 (rep (s.last + 1) [false] (cons true r)))
  | true, true, true => some ⟨1, (s.last + 1) :: s.a, r⟩

theorem cells3 (r : Tape) : r = cons (r 0) (cons (r 1) (cons (r 2) (tail (tail (tail r))))) := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => rfl

theorem ones_eat (l : Nat) (r : Tape) :
    cons true (rep l [true] (cons true (cons true r))) = rep (l + 3) [true] r := by
  show app [true] (rep l [true] (app [true] (app [true] r))) = _
  rw [rep_app_comm, rep_app_comm]
  rfl

theorem blanks2 (l : Nat) (r : Tape) : cons false (rep l [false] (cons false r)) = rep (l + 2) [false] r := by
  show app [false] (rep l [false] (app [false] r)) = _
  rw [rep_app_comm]
  rfl

theorem plus_of {n : Nat} {c d : Config} (h : steps (n + 1) c = some d) : Plus trans c d := ⟨n, h⟩

theorem lands (s : Pos) (c : Config) (h : c = s.cfg) : Lands trans (fun s c => c = s.cfg) c (next s) := by
  subst h
  obtain ⟨l, a, r⟩ := s
  have e2 : runs a = rep (pop a).1 [true] (cons false (rep (pop (pop a).2).1 [true] (cons false (runs (pop (pop a).2).2)))) := by
    rw [← runs_pop, ← runs_pop]
  have hr := cells3 r
  generalize tail (tail (tail r)) = q at hr
  cases h0 : r 0 <;> cases h1 : r 1 <;> cases h2 : r 2 <;> rw [h0, h1, h2] at hr <;> subst hr
  · refine ⟨_, plus_of (n := 3 * (pop a).1 + l + 7) (?_ : _ = some _), rfl⟩
    have h := r000 (pop a).1 l (runs (pop a).2) q
    rw [← runs_pop, ones_eat] at h
    simp only [Pos.cfg, Pos.eat2]
    refine h.trans ?_
    rw [runs_pop (pop a).2]
    rfl
  · exact ⟨_, plus_of (n := 2) (r001 _ q), rfl⟩
  · exact ⟨2, _, r010 _ q, rfl⟩
  · refine ⟨_, plus_of (n := 3 * l + 8) (?_ : _ = some _), rfl⟩
    have h := r011 l (runs a) q
    rw [blanks2] at h
    simp only [Pos.cfg, Pos.eat1]
    refine h.trans ?_
    rw [runs_pop a]
    rfl
  · refine ⟨_, plus_of (n := 3 * l + 8) (?_ : _ = some _), rfl⟩
    have h := r100 l (runs a) q
    simp only [Pos.cfg, Pos.eat1]
    refine h.trans ?_
    rw [runs_pop a]
    rfl
  · exact ⟨_, plus_of (n := 2) (r101 _ q), rfl⟩
  · refine ⟨_, plus_of (n := 3 * l + 10) (?_ : _ = some _), rfl⟩
    have h := r110 l (runs a) q
    simp only [Pos.cfg, Pos.eat1]
    refine h.trans ?_
    rw [runs_pop a]
    rfl
  · exact ⟨_, plus_of (n := 4) (r111 _ q), rfl⟩

/-- The run from blank tape at step 23. -/
def start : Pos := ⟨2, [], cons false (cons false (cons false (cons true blank)))⟩

theorem start_reached : ∃ t c, steps t init = some c ∧ c = start.cfg := by
  refine ⟨23, start.cfg, ?_, rfl⟩
  have h : steps 23 (init : Config) = some ⟨cons true (cons true blank), cons false (cons false (cons false (cons true blank))), .D⟩ := rfl
  refine h.trans ?_
  show _ = some (⟨cons true (cons true (cons false blank)), _, _⟩ : Config)
  rw [cons_false_blank]
  rfl

/-- **The machine halts from blank tape if and only if some move of the map finds the cells 0 1 0.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbit next start n = none :=
  halts_iff_orbit start_reached lands

/-- A move stops exactly at the cells 0 1 0. -/
theorem next_none (s : Pos) : next s = none ↔ s.r 0 = false ∧ s.r 1 = true ∧ s.r 2 = false := by
  unfold next
  cases s.r 0 <;> cases s.r 1 <;> cases s.r 2 <;> simp

/-! ### Lengths mod 3 -/

/-- No run left of the last one has length 1 mod 3, and the last one is not divisible by 3. -/
def Pos.Mod3 (s : Pos) : Prop := s.last % 3 ≠ 0 ∧ ∀ k ∈ s.a, k % 3 ≠ 1

theorem pop_mod {a : List Nat} (h : ∀ k ∈ a, k % 3 ≠ 1) : (pop a).1 % 3 ≠ 1 ∧ ∀ k ∈ (pop a).2, k % 3 ≠ 1 := by
  cases a with
  | nil => simp [pop]
  | cons k a => exact ⟨h k (by simp), fun j hj => h j (by simp only [pop] at hj; simp [hj])⟩

theorem next_mod {s t : Pos} (hs : s.Mod3) (h : next s = some t) : t.Mod3 := by
  obtain ⟨hl, ha⟩ := hs
  have p1 := pop_mod ha
  have p2 := pop_mod p1.2
  have q1 : ((pop s.a).1 + 2) % 3 ≠ 0 := by have := p1.1; omega
  have q2 : ((pop (pop s.a).2).1 + 2) % 3 ≠ 0 := by have := p2.1; omega
  have q3 : (s.last + 3) % 3 ≠ 0 := by omega
  have q4 : ∀ k ∈ (s.last + 1) :: s.a, k % 3 ≠ 1 := by
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · omega
    · exact ha k hk
  unfold next at h
  cases h0 : s.r 0 <;> cases h1 : s.r 1 <;> cases h2 : s.r 2 <;> simp only [h0, h1, h2] at h <;>
    first
    | (cases h; done)
    | (injection h with h; subst h
       first
       | exact ⟨q2, p2.2⟩
       | exact ⟨q1, p1.2⟩
       | exact ⟨q3, ha⟩
       | exact ⟨by simp, q4⟩)

/-- All along the run from blank tape the last run is not divisible by 3. -/
theorem orbit_mod : ∀ n s, orbit next start n = some s → s.Mod3
  | 0, s, h => by
    injection h with h
    subst h
    exact ⟨by simp [start], by simp [start]⟩
  | n + 1, s, h => by
    simp only [orbit] at h
    cases e : orbit next start n with
    | none => rw [e] at h; cases h
    | some t => rw [e] at h; exact next_mod (orbit_mod n t e) h

/-- The runs left of the last one: the leftmost is 0 mod 3, all others are 2 mod 3. -/
def Chain : List Nat → Prop
  | [] => False
  | [c] => c % 3 = 0
  | k :: a => k % 3 = 2 ∧ Chain a

/-- The last run is 2 mod 3 when it is the leftmost one, and 1 mod 3 otherwise. -/
def Shape (l : Nat) (a : List Nat) : Prop := (l % 3 = 2 ∧ a = []) ∨ (l % 3 = 1 ∧ Chain a)

theorem shape_pop {l : Nat} {a : List Nat} (h : Shape l a) : Shape ((pop a).1 + 2) (pop a).2 := by
  match a with
  | [] => exact Or.inl ⟨by simp [pop], rfl⟩
  | [c] =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · exact Or.inl ⟨by simp only [Chain] at h; simp only [pop]; omega, rfl⟩
  | k :: j :: a =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · exact Or.inr ⟨by have := h.1; simp only [pop]; omega, h.2⟩

theorem shape_push {l : Nat} {a : List Nat} (h : Shape l a) : Shape 1 ((l + 1) :: a) := by
  rcases h with ⟨h, rfl⟩ | ⟨h, c⟩
  · exact Or.inr ⟨rfl, by simp only [Chain]; omega⟩
  · refine Or.inr ⟨rfl, ?_⟩
    cases a with
    | nil => cases c
    | cons k a => exact ⟨by omega, c⟩

theorem next_shape {s t : Pos} (hs : Shape s.last s.a) (h : next s = some t) : Shape t.last t.a := by
  have q1 := shape_pop hs
  have q2 := shape_pop q1
  have q3 : Shape (s.last + 3) s.a := by
    rcases hs with ⟨h, e⟩ | ⟨h, e⟩
    · exact Or.inl ⟨by omega, e⟩
    · exact Or.inr ⟨by omega, e⟩
  have q4 := shape_push hs
  unfold next at h
  cases h0 : s.r 0 <;> cases h1 : s.r 1 <;> cases h2 : s.r 2 <;> simp only [h0, h1, h2] at h <;>
    first
    | (cases h; done)
    | (injection h with h; subst h
       first
       | exact q2
       | exact q1
       | exact q3
       | exact q4)

/-- All along the run from blank tape the runs of ones have this shape. -/
theorem orbit_shape : ∀ n s, orbit next start n = some s → Shape s.last s.a
  | 0, s, h => by
    injection h with h
    subst h
    exact Or.inl ⟨rfl, rfl⟩
  | n + 1, s, h => by
    simp only [orbit] at h
    cases e : orbit next start n with
    | none => rw [e] at h; cases h
    | some t => rw [e] at h; exact next_shape (orbit_shape n t e) h

/-! ### What has to happen before a halt -/

/-- The tape starts with a single 1. -/
def Lone (r : Tape) : Prop := r 0 = true ∧ r 1 = false

/-- No single 1 stands between two blanks. -/
def Safe (r : Tape) : Prop := ∀ i, r i = false → r (i + 1) = true → r (i + 2) = true

theorem safe_blank : Safe blank := fun _ _ h => by cases h

theorem safe_tail {r : Tape} (h : Safe r) : Safe (tail r) := fun i => h (i + 1)

theorem safe_true {r : Tape} (h : Safe r) : Safe (cons true r) := by
  intro i a b
  cases i with
  | zero => cases a
  | succ i => exact h i a b

theorem safe_false {r : Tape} (h : Safe r) (l : ¬ Lone r) : Safe (cons false r) := by
  intro i a b
  cases i with
  | zero =>
    have b : r 0 = true := b
    show r 1 = true
    cases e : r 1 with
    | true => rfl
    | false => exact absurd ⟨b, e⟩ l
  | succ i => exact h i a b

theorem safe_trues {r : Tape} (h : Safe r) : ∀ n, Safe (rep n [true] r)
  | 0 => h
  | n + 1 => safe_true (safe_trues h n)

theorem safe_falses {r : Tape} (h : Safe r) (l : ¬ Lone r) : ∀ n, Safe (rep n [false] r)
  | 0 => h
  | 1 => safe_false h l
  | n + 2 => safe_false (safe_falses h l (n + 1)) (fun x => by cases x.1)

/-- Safe, or a single 1 stands behind exactly two blanks and all is safe after it. -/
def Good (r : Tape) : Prop := Safe r ∨ ∃ q, r = cons false (cons false (cons true q)) ∧ Safe q

/-- The moves that can prepare a halt: `100` or `110` before a blank with more than a single 1 left of the head, and `011` on a run
of exactly three ones. -/
def Risky (s : Pos) : Prop :=
  (s.r 0 = true ∧ s.r 2 = false ∧ s.r 3 = false ∧ s.last ≠ 1) ∨
  (s.r 0 = false ∧ s.r 1 = true ∧ s.r 2 = true ∧ s.r 3 = true ∧ s.r 4 = false)

theorem good_not_none {s : Pos} (g : Good s.r) : next s ≠ none := by
  intro h
  obtain ⟨h0, h1, h2⟩ := (next_none s).1 h
  rcases g with g | ⟨q, e, _⟩
  · have := g 0 h0 h1
    rw [h2] at this
    cases this
  · rw [e] at h1
    cases h1

theorem good_next {s t : Pos} (g : Good s.r) (d : ¬ Risky s) (h : next s = some t) : Good t.r := by
  rcases g with g | ⟨q, e, sq⟩
  · have sq : Safe (tail (tail (tail s.r))) := safe_tail (safe_tail (safe_tail g))
    have t0 : (tail (tail (tail s.r))) 0 = s.r 3 := rfl
    have t1 : (tail (tail (tail s.r))) 1 = s.r 4 := rfl
    have st : Safe (s.eat2 (tail (tail (tail s.r)))).r :=
      safe_falses (safe_trues sq _) (fun x => by cases x.2) _
    unfold next at h
    cases h0 : s.r 0 <;> cases h1 : s.r 1 <;> cases h2 : s.r 2 <;> simp only [h0, h1, h2] at h
    · injection h with h; subst h; exact Or.inl st
    · injection h with h; subst h; exact Or.inl sq
    · cases h
    · injection h with h; subst h
      refine Or.inl (safe_falses sq ?_ _)
      intro x
      exact d (Or.inr ⟨h0, h1, h2, x.1, x.2⟩)
    · injection h with h; subst h
      cases h3 : s.r 3 with
      | true =>
        refine Or.inl (safe_falses (safe_true sq) ?_ _)
        intro x
        have : s.r 3 = false := x.2
        rw [h3] at this
        cases this
      | false =>
        have hl : s.last = 1 := Classical.byContradiction fun hl => d (Or.inl ⟨h0, h2, h3, hl⟩)
        refine Or.inr ⟨_, ?_, sq⟩
        simp only [Pos.eat1, hl]
        rfl
    · injection h with h; subst h; exact Or.inl sq
    · injection h with h; subst h
      cases h3 : s.r 3 with
      | true =>
        refine Or.inl (safe_falses (safe_true sq) ?_ _)
        intro x
        have : s.r 3 = false := x.2
        rw [h3] at this
        cases this
      | false =>
        have hl : s.last = 1 := Classical.byContradiction fun hl => d (Or.inl ⟨h0, h2, h3, hl⟩)
        refine Or.inr ⟨_, ?_, sq⟩
        simp only [Pos.eat1, hl]
        rfl
    · injection h with h; subst h; exact Or.inl sq
  · have h0 : s.r 0 = false := by rw [e]; rfl
    have h1 : s.r 1 = false := by rw [e]; rfl
    have h2 : s.r 2 = true := by rw [e]; rfl
    unfold next at h
    simp only [h0, h1, h2] at h
    injection h with h
    subst h
    refine Or.inl ?_
    show Safe (tail (tail (tail s.r)))
    rw [e]
    exact sq

/-- From a good tape: a halt after n moves needs a risky move before. -/
theorem risky_first {s0 : Pos} {m : Nat} (g : ∀ s, orbit next s0 m = some s → Good s.r) (some0 : ∃ s, orbit next s0 m = some s) :
    ∀ n, (∀ k s, k < m + n → orbit next s0 k = some s → ¬ Risky s) → ∃ s, orbit next s0 (m + n) = some s ∧ Good s.r
  | 0, _ => by obtain ⟨s, h⟩ := some0; exact ⟨s, h, g s h⟩
  | n + 1, d => by
    obtain ⟨s, h, gs⟩ := risky_first g some0 n (fun k s hk => d k s (by omega))
    have e : orbit next s0 (m + (n + 1)) = next s := by
      show orbit next s0 ((m + n) + 1) = _
      simp only [orbit, h]
      rfl
    cases ht : next s with
    | none => exact absurd ht (good_not_none gs)
    | some t => exact ⟨t, e.trans ht, good_next gs (d _ s (by omega) h) ht⟩

/-- **If the machine halts from blank tape, it first makes one of the risky moves.** -/
theorem halt_needs_risky (h : HaltsFromBlank) : ∃ k s, orbit next start k = some s ∧ Risky s := by
  obtain ⟨n, hn⟩ := halts_iff.1 h
  apply Classical.byContradiction
  intro no
  have s1 : orbit next start 1 = some ⟨2, [], rep 5 [true] (cons true blank)⟩ := rfl
  obtain ⟨s, hs, _⟩ := risky_first (s0 := start) (m := 1)
    (fun s hs => by
      rw [s1] at hs
      injection hs with hs
      subst hs
      exact Or.inl (safe_trues (safe_true safe_blank) 5)) ⟨_, s1⟩ n (fun k s _ hs hr => no ⟨k, s, hs, hr⟩)
  have up : ∀ j, orbit next start (n + j) = none := by
    intro j
    induction j with
    | zero => exact hn
    | succ j ih =>
      show orbit next start ((n + j) + 1) = none
      simp only [orbit, ih]
      rfl
  rw [Nat.add_comm, up 1] at hs
  cases hs

/-- The run from blank tape in state C (the machine 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA, mirrored, states renamed), at step 3. -/
theorem halts_iff_C : Halts trans (blankCfg .C : Config) ↔ ∃ n, orbit next ⟨2, [], blank⟩ n = none := by
  refine halts_iff_orbit ⟨3, _, ?_, rfl⟩ lands
  have h : steps 3 (blankCfg .C : Config) = some ⟨cons true (cons true blank), blank, .D⟩ := rfl
  refine h.trans ?_
  show _ = some (⟨cons true (cons true (cons false blank)), _, _⟩ : Config)
  rw [cons_false_blank]

/-- The same need for a risky move from state C. -/
theorem halt_needs_risky_C (h : Halts trans (blankCfg .C : Config)) :
    ∃ k s, orbit next ⟨2, [], blank⟩ k = some s ∧ Risky s := by
  obtain ⟨n, hn⟩ := halts_iff_C.1 h
  apply Classical.byContradiction
  intro no
  obtain ⟨s, hs, _⟩ := risky_first (s0 := ⟨2, [], blank⟩) (m := 0)
    (fun s hs => by injection hs with hs; subst hs; exact Or.inl safe_blank) ⟨_, rfl⟩ n
    (fun k s _ hs hr => no ⟨k, s, hs, hr⟩)
  rw [Nat.zero_add, hn] at hs
  cases hs
