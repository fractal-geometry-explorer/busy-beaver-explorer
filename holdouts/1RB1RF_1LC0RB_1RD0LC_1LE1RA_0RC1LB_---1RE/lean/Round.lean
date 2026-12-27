import Machine
import TM.Fin

/-!
# The round as a letter system, as a program proved sound

The README's round model (`py/roundmodel/model.py`): the tape at the left end is `K w = 0^inf C> 0 w` with `w` a word
of letters `D = 1110`, `o = 01110`, `0 = 000`, `1 = 010` and fragments; a *call* `V` enters the rest of the tape in
state A and comes back one cell to its left in state C, a *port* `P` does the same on `110` followed by the rest.

Nothing here lists the laws.  A law is found by a run of the machine on a finite *window* (the first few letters), in
which the rest of the tape is never read: each time the head would enter the rest in state A it makes a call there,
and the calls are applied to the rest afterwards, in order (`crun`, `crun_sound`).  Runs of calls are passed through
doublers, transparent letters and binary digits at once (`calls_D`, `calls_o`, `calls_dig`).  `evo` puts this
together and counts the steps, on a word followed by blank tape or by a tape it never reads (then it hands on the
calls that reach it); `evo_sound` proves that what it computes is what the machine does.  `round` is one round,
`K w -> K w'` (`round_sound`).  `frounds` runs rounds with frozen stretches: a stretch at the left that the calls
coming in leave unchanged is checked once and then skipped (`frounds_sound`).  Kernel only.  Written by hand.
-/

namespace H147183

open TM

/-! ## Calls -/

/-- The two kinds of call. -/
inductive Op where
  | V | P
  deriving DecidableEq, Repr

/-- The cells a port call starts on. -/
def p110 : List Bool := [true, true, false]

/-- A call on the tape `T` (for `P`, on `110` followed by `T`): started in state A, it comes back one cell to the
left in state C after `n` steps, having changed `T` into `T'`, whatever stands on the left. -/
def Call : Op → Tape → Tape → Nat → Prop
  | .V, T, T', n => ∀ L, steps n ⟨L, T, .A⟩ = some ⟨tail L, cons (L 0) T', .C⟩
  | .P, T, T', n => ∀ L, steps n ⟨L, app p110 T, .A⟩ = some ⟨tail L, cons (L 0) T', .C⟩

/-- A sequence of calls, in order, taking `T` to `T'` in `n` steps in all. -/
def Calls : List Op → Tape → Tape → Nat → Prop
  | [], T, T', n => T' = T ∧ n = 0
  | o :: os, T, T', n => ∃ T₁ n₁ n₂, Call o T T₁ n₁ ∧ Calls os T₁ T' n₂ ∧ n = n₁ + n₂

theorem calls_append : ∀ (a b : List Op) {T T₁ T₂ : Tape} {n₁ n₂ : Nat}, Calls a T T₁ n₁ → Calls b T₁ T₂ n₂ →
    Calls (a ++ b) T T₂ (n₁ + n₂)
  | [], _, _, _, _, _, _, ⟨h1, h2⟩, hb => by subst h1; subst h2; simpa using hb
  | _ :: a, b, _, _, _, _, n₂, ⟨U, m₁, m₂, hc, ha, hn⟩, hb =>
    ⟨U, m₁, m₂ + n₂, hc, calls_append a b ha hb, by omega⟩

theorem calls_one {o : Op} {T T' : Tape} {n : Nat} (h : Call o T T' n) : Calls [o] T T' n :=
  ⟨T', n, 0, h, ⟨rfl, rfl⟩, rfl⟩

/-! ## Runs on a window -/

/-- A window: the cells left of the head (nearest first), the cells from the head on, and the state. -/
structure Win where
  l : List Bool
  r : List Bool
  st : St

/-- The window with the tape `L` on its left and `T` on its right. -/
def over (c : Win) (L T : Tape) : Config := ⟨app c.l L, app c.r T, c.st⟩

/-- Run the window.  `stop`: end when the head is on the leftmost cell in state C (used for the round); otherwise
end when the head leaves the window on the left in state C (a call returns).  `atEnd`: the rest is blank and is
read as such; otherwise the head entering the rest in state A is a call `V` there, and the head on a final `110` in
state A is a call `P` there.  The result: the window's cells at the end, the calls made on the rest, in order, and
the number of steps on the window. -/
def crun : Nat → Bool → Bool → Win → Option (List Bool × List Op × Nat)
  | 0, _, _, _ => none
  | f + 1, stop, atEnd, c =>
    if stop ∧ c.l = [] ∧ c.st = .C then some (c.r, [], 0) else
    match c.r with
    | [] =>
      if atEnd then crun f stop atEnd ⟨c.l, [false], c.st⟩ else
      if c.st = .A then
        match c.l with
        | a :: l => (crun f stop atEnd ⟨l, [a], .C⟩).map fun x => (x.1, .V :: x.2.1, x.2.2)
        | [] => none
      else none
    | x :: r =>
      if ¬atEnd ∧ c.st = .A ∧ x :: r = p110 then
        match c.l with
        | a :: l => (crun f stop atEnd ⟨l, [a], .C⟩).map fun x => (x.1, .P :: x.2.1, x.2.2)
        | [] => none
      else
      match trans c.st x with
      | none => none
      | some (w, .R, s) => (crun f stop atEnd ⟨w :: c.l, r, s⟩).map fun x => (x.1, x.2.1, x.2.2 + 1)
      | some (w, .L, s) =>
        match c.l with
        | b :: l => (crun f stop atEnd ⟨l, b :: w :: r, s⟩).map fun x => (x.1, x.2.1, x.2.2 + 1)
        | [] => if ¬stop ∧ s = .C then some (w :: r, [], 1) else none

/-- Where a window run ends. -/
def Fin' (stop : Bool) (L : Tape) (out : List Bool) (T' : Tape) : Config :=
  if stop then ⟨L, app out T', .C⟩ else ⟨tail L, cons (L 0) (app out T'), .C⟩

theorem step_R {c : Win} {x w : Bool} {r : List Bool} {s : St} (hr : c.r = x :: r)
    (ht : trans c.st x = some (w, .R, s)) (L T : Tape) :
    step (over c L T) = some (over ⟨w :: c.l, r, s⟩ L T) := by
  obtain ⟨l, r0, st⟩ := c
  simp only at hr; subst hr
  simp only [step, TM.step, over, app_cons, cons_zero] at ht ⊢
  rw [ht]; rfl

theorem step_L {c : Win} {x w b : Bool} {r l : List Bool} {s : St} (hr : c.r = x :: r) (hl : c.l = b :: l)
    (ht : trans c.st x = some (w, .L, s)) (L T : Tape) :
    step (over c L T) = some (over ⟨l, b :: w :: r, s⟩ L T) := by
  obtain ⟨l0, r0, st⟩ := c
  simp only at hr hl; subst hr; subst hl
  simp only [step, TM.step, over, app_cons, cons_zero] at ht ⊢
  rw [ht]; rfl

theorem step_exit {c : Win} {x w : Bool} {r : List Bool} {s : St} (hr : c.r = x :: r) (hl : c.l = [])
    (ht : trans c.st x = some (w, .L, s)) (L T : Tape) :
    step (over c L T) = some ⟨tail L, cons (L 0) (app (w :: r) T), s⟩ := by
  obtain ⟨l0, r0, st⟩ := c
  simp only at hr hl; subst hr; subst hl
  simp only [step, TM.step, over, app_cons, app_nil, cons_zero] at ht ⊢
  rw [ht]; rfl

/-- What a window run proves: started on the window with any tape `L` on the left and the rest `T` on the right
(blank if `atEnd`), if the calls it made take `T` to `T'`, the run ends as `Fin'` says, with the window's steps plus
the calls' steps. -/
theorem crun_sound : ∀ (f : Nat) (stop atEnd : Bool) (c : Win) (out : List Bool) (os : List Op) (k : Nat),
    crun f stop atEnd c = some (out, os, k) → ∀ (T : Tape), (atEnd = true → T = blank) →
    ∀ (T' : Tape) (m : Nat), Calls os T T' m → ∀ L, steps (k + m) (over c L T) = some (Fin' stop L out T')
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [crun] at h
  | f + 1, stop, atEnd, ⟨l, r, st⟩, out, os, k, h, T, hT, T', m, hc, L => by
    simp only [crun] at h
    split at h
    · rename_i hs
      obtain ⟨hstop, hl, hst⟩ := hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := hc
      subst hl; subst hst
      simp [Fin', hstop, over]
    · split at h
      · -- the head is on the rest
        split at h
        · rename_i hae
          have hb := hT hae
          subst hb
          have e : over ⟨l, [], st⟩ L blank = over ⟨l, [false], st⟩ L blank := by
            simp only [over, app_nil, app_cons, cons_false_blank]
          rw [e]
          exact crun_sound f stop atEnd _ out os k h blank hT T' m hc L
        · split at h
          · rename_i hae hA
            split at h
            · rename_i a l' _
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨⟨o1, os1, k1⟩, h1, he⟩ := h
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl⟩ := he
              obtain ⟨T₁, n₁, n₂, hcall, hrest, rfl⟩ := hc
              have h2 := crun_sound f stop atEnd _ o1 os1 k1 h1 T₁ (fun e => absurd e hae) T' n₂ hrest L
              have h0 : steps n₁ (over ⟨a :: l', [], st⟩ L T) = some (over ⟨l', [a], .C⟩ L T₁) := by
                subst hA
                have := hcall (app (a :: l') L)
                simpa [over] using this
              have := steps_seq trans h0 h2
              rw [show k1 + (n₁ + n₂) = n₁ + (k1 + n₂) by omega]; exact this
            · cases h
          · cases h
      · rename_i x r'
        split at h
        · rename_i hP
          obtain ⟨hae, hA, hp⟩ := hP
          split at h
          · rename_i a l' _
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨o1, os1, k1⟩, h1, he⟩ := h
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl, rfl⟩ := he
            obtain ⟨T₁, n₁, n₂, hcall, hrest, rfl⟩ := hc
            have h2 := crun_sound f stop atEnd _ o1 os1 k1 h1 T₁ (fun e => absurd e hae) T' n₂ hrest L
            have h0 : steps n₁ (over ⟨a :: l', x :: r', st⟩ L T) = some (over ⟨l', [a], .C⟩ L T₁) := by
              subst hA
              have := hcall (app (a :: l') L)
              rw [hp]; simpa [over] using this
            have := steps_seq trans h0 h2
            rw [show k1 + (n₁ + n₂) = n₁ + (k1 + n₂) by omega]; exact this
          · cases h
        · split at h
          · cases h
          · rename_i w s ht
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨o1, os1, k1⟩, h1, he⟩ := h
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl, rfl⟩ := he
            have h2 := crun_sound f stop atEnd _ o1 os1 k1 h1 T hT T' m hc L
            rw [show k1 + 1 + m = (k1 + m) + 1 by omega]
            exact (steps_succ_of_step trans _ (step_R (c := ⟨l, x :: r', st⟩) rfl ht L T)).trans h2
          · rename_i w s ht
            split at h
            · rename_i b l' _
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨⟨o1, os1, k1⟩, h1, he⟩ := h
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl⟩ := he
              have h2 := crun_sound f stop atEnd _ o1 os1 k1 h1 T hT T' m hc L
              rw [show k1 + 1 + m = (k1 + m) + 1 by omega]
              exact (steps_succ_of_step trans _ (step_L (c := ⟨b :: l', x :: r', st⟩) rfl rfl ht L T)).trans h2
            · split at h
              · rename_i hs
                obtain ⟨hstop, rfl⟩ := hs
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                obtain ⟨rfl, rfl⟩ := hc
                refine (steps_succ_of_step trans _ (step_exit (c := ⟨[], x :: r', st⟩) rfl rfl ht L _)).trans ?_
                simp [Fin', hstop]
              · cases h

/-! ## Words of letters -/

/-- The letters: a doubler `D = 1110`, a transparent letter `o = 01110`, the binary digits `0 = 000`, `1 = 010`. -/
def LD : List Bool := [true, true, true, false]
def Lo : List Bool := [false, true, true, true, false]
def L0 : List Bool := [false, false, false]
def L1 : List Bool := [false, true, false]

/-- A word: a list of pieces (letters, fragments, end words). -/
abbrev Word := List (List Bool)

/-- The tape a word stands for, blank beyond it. -/
def tape (w : Word) : Tape := app w.flatten blank

theorem tape_cons (a : List Bool) (w : Word) : tape (a :: w) = app a (tape w) := by
  simp [tape, app_app]

theorem tape_append (a b : Word) : tape (a ++ b) = app a.flatten (tape b) := by
  simp [tape, app_app]

theorem tape_take_drop (n : Nat) (w : Word) : tape w = app (w.take n).flatten (tape (w.drop n)) := by
  rw [← tape_append, List.take_append_drop]

/-- Cut trailing 0s. -/
def strip : List Bool → List Bool
  | [] => []
  | a :: l => if strip l = [] ∧ a = false then [] else a :: strip l

theorem app_strip : ∀ l : List Bool, app (strip l) blank = app l blank
  | [] => rfl
  | a :: l => by
    simp only [strip]
    split
    · rename_i h
      obtain ⟨h1, rfl⟩ := h
      rw [app_cons, ← app_strip l, h1, app_nil, cons_false_blank]
    · rw [app_cons, app_cons, app_strip l]

/-- The letter at the start of a list of cells, if any. -/
def letterAt (s : List Bool) : Option (List Bool) :=
  [Lo, LD, L0, L1].find? fun t => t.isPrefixOf s

/-- Cut cells into letters and fragments (a fragment runs up to the next place where a letter starts), as
`py/roundmodel/model.py` does.  `frag` holds the fragment so far, reversed. -/
def tokAux : Nat → List Bool → List Bool → Word
  | 0, s, frag => [frag.reverse ++ s]
  | f + 1, s, frag =>
    match s with
    | [] => if frag = [] then [] else [frag.reverse]
    | b :: s' =>
      match letterAt s with
      | some t => (if frag = [] then [] else [frag.reverse]) ++ t :: tokAux f (s.drop t.length) []
      | none => tokAux f s' (b :: frag)

/-- Cut cells into pieces; falls back to one piece if the cut does not give the cells back. -/
def tok (s : List Bool) : Word :=
  let t := tokAux (s.length + 1) s []
  if t.flatten = s then t else [s]

theorem tok_flatten (s : List Bool) : (tok s).flatten = s := by
  unfold tok; dsimp only; split
  · assumption
  · simp

/-! ## Passing runs of calls through letters -/

theorem call_D {T T₁ T₂ : Tape} {n₁ n₂ : Nat} (h₁ : Call .V T T₁ n₁) (h₂ : Call .V T₁ T₂ n₂) :
    Call .V (app LD T) (app LD T₂) (25 + n₁ + n₂) := by
  intro L
  have := crun_sound 1000 false false ⟨[], LD, .A⟩ LD [.V, .V] 25 (by decide) T (by simp) T₂ (n₁ + n₂)
    ⟨T₁, n₁, n₂, h₁, ⟨T₂, n₂, 0, h₂, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ L
  rw [show 25 + n₁ + n₂ = 25 + (n₁ + n₂) by omega]
  simpa [over, Fin'] using this

theorem call_o {T T₁ : Tape} {n₁ : Nat} (h₁ : Call .V T T₁ n₁) : Call .V (app Lo T) (app Lo T₁) (14 + n₁) := by
  intro L
  have := crun_sound 1000 false false ⟨[], Lo, .A⟩ Lo [.V] 14 (by decide) T (by simp) T₁ n₁ (calls_one h₁) L
  simpa [over, Fin'] using this

theorem call_0 (T : Tape) : Call .V (app L0 T) (app L1 T) 3 := by
  intro L
  have := crun_sound 1000 false false ⟨[], L0, .A⟩ L1 [] 3 (by decide) T (by simp) T 0 ⟨rfl, rfl⟩ L
  simpa [over, Fin'] using this

theorem call_1 {T T₁ : Tape} {n₁ : Nat} (h₁ : Call .V T T₁ n₁) : Call .V (app L1 T) (app L0 T₁) (8 + n₁) := by
  intro L
  have := crun_sound 1000 false false ⟨[], L1, .A⟩ L0 [.V] 8 (by decide) T (by simp) T₁ n₁ (calls_one h₁) L
  simpa [over, Fin'] using this

theorem calls_D : ∀ (k : Nat) {T T' : Tape} {m : Nat}, Calls (List.replicate (2 * k) .V) T T' m →
    Calls (List.replicate k .V) (app LD T) (app LD T') (k * 25 + m)
  | 0, _, _, _, ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨rfl, rfl⟩
  | k + 1, T, T', m, h => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] at h
    obtain ⟨T₁, n₁, r₁, h₁, ⟨T₂, n₂, n₃, h₂, h₃, rfl⟩, rfl⟩ := h
    exact ⟨app LD T₂, 25 + n₁ + n₂, k * 25 + n₃, call_D h₁ h₂, calls_D k h₃, by rw [Nat.succ_mul]; omega⟩

theorem calls_o : ∀ (k : Nat) {T T' : Tape} {m : Nat}, Calls (List.replicate k .V) T T' m →
    Calls (List.replicate k .V) (app Lo T) (app Lo T') (k * 14 + m)
  | 0, _, _, _, ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨rfl, rfl⟩
  | k + 1, T, T', m, h => by
    obtain ⟨T₁, n₁, n₂, h₁, h₂, rfl⟩ := h
    exact ⟨app Lo T₁, 14 + n₁, k * 14 + n₂, call_o h₁, calls_o k h₂, by rw [Nat.succ_mul]; omega⟩

/-- The binary digit `b` (0 or 1). -/
def dig (b : Nat) : List Bool := if b % 2 = 1 then L1 else L0

theorem calls_dig : ∀ (k b : Nat) {T T' : Tape} {m : Nat}, b < 2 →
    Calls (List.replicate ((b + k) / 2) .V) T T' m →
    Calls (List.replicate k .V) (app (dig b) T) (app (dig ((b + k) % 2)) T')
      (8 * ((b + k) / 2) + 3 * (k - (b + k) / 2) + m)
  | 0, b, T, T', m, hb, h => by
    rw [show (b + 0) / 2 = 0 by omega] at h
    obtain ⟨h1, h2⟩ := h; subst h1; subst h2
    refine ⟨?_, by omega⟩
    rw [show (b + 0) % 2 = b by omega]
  | k + 1, b, T, T', m, hb, h => by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · -- the digit 0 becomes 1, nothing passes
      have h' : Calls (List.replicate ((1 + k) / 2) .V) T T' m := by
        rw [show (1 + k) / 2 = (0 + (k + 1)) / 2 by omega]; exact h
      have := calls_dig k 1 (by omega) h'
      rw [show (0 + (k + 1)) % 2 = (1 + k) % 2 by omega]
      exact ⟨app (dig 1) T, 3, _, call_0 T, this, by omega⟩
    · -- the digit 1 becomes 0 and passes one call
      rw [show (1 + (k + 1)) / 2 = (0 + k) / 2 + 1 by omega] at h
      obtain ⟨T₁, n₁, n₂, h₁, h₂, rfl⟩ := h
      have := calls_dig k 0 (by omega) h₂
      rw [show (1 + (k + 1)) % 2 = (0 + k) % 2 by omega]
      exact ⟨app (dig 0) T₁, 8 + n₁, _, call_1 h₁, this, by omega⟩

/-! ## The evaluator -/

/-- Fuel for a window run. -/
def winFuel : Nat := 2000

/-- Find a law for the call `op` on the word `w`: run the window of the first `n` pieces, for `n = 1..6`, the
smallest that works.  If the word is `closed` (blank beyond it) and the window is all of it, the blank is read;
otherwise what lies beyond the window is never read.  The result: the window's new pieces, the calls on what lies
beyond (in order), the steps on the window, and `n`. -/
def law (closed : Bool) (op : Op) (w : Word) : Option (Word × List Op × Nat × Nat) :=
  lawRev closed op w [1, 2, 3, 4, 5, 6]
where
  lawRev (closed : Bool) (op : Op) (w : Word) : List Nat → Option (Word × List Op × Nat × Nat)
    | [] => none
    | n :: ns =>
      let bits := (if op = .P then p110 else []) ++ (w.take n).flatten
      let last := (w.drop n).isEmpty
      let atEnd := closed && last
      match crun winFuel false atEnd ⟨[], bits, .A⟩ with
      | some (out, os, k) =>
        if atEnd then (if os = [] then some (tok (strip out), [], k, n) else none)
        else some (tok out, os, k, n)
      | none => if last then none else lawRev closed op w ns

theorem law_sound {closed : Bool} {op : Op} {w pre : Word} {os : List Op} {k n : Nat}
    (h : law closed op w = some (pre, os, k, n)) {R : Tape} (hR : closed = true → R = blank)
    {T' : Tape} {m : Nat} (hc : Calls os (app (w.drop n).flatten R) T' m) :
    Call op (app w.flatten R) (app pre.flatten T') (k + m) := by
  unfold law at h
  generalize [1, 2, 3, 4, 5, 6] = ns at h
  induction ns with
  | nil => simp [law.lawRev] at h
  | cons n' ns ih =>
    simp only [law.lawRev] at h
    have hw : app w.flatten R = app (w.take n').flatten (app (w.drop n').flatten R) := by
      rw [app_app, ← List.flatten_append, List.take_append_drop]
    split at h
    · rename_i out os' k' hrun
      split at h
      · rename_i hae
        split at h
        · rename_i hos
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          subst hos
          simp only [Bool.and_eq_true] at hae
          have hd : w.drop n' = [] := List.isEmpty_iff.mp hae.2
          have hb := hR hae.1
          subst hb
          obtain ⟨rfl, rfl⟩ := hc
          rw [hd] at hw
          rw [tok_flatten, hd, List.flatten_nil, app_nil, app_strip, Nat.add_zero, hw]
          cases op <;>
          · intro L
            have := crun_sound winFuel false _ _ out [] k' hrun blank (fun _ => rfl) blank 0 ⟨rfl, rfl⟩ L
            simp_all [over, Fin', p110, app_app]
        · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [tok_flatten, hw]
        cases op <;>
        · intro L
          have := crun_sound winFuel false _ _ out os' k' hrun (app (w.drop n').flatten R)
            (fun e => by simp_all) T' m hc L
          simp_all [over, Fin', p110, app_app]
    · split at h
      · cases h
      · exact ih h

/-- Runs of calls: `(V, k)` is `k` calls `V`, `(P, k)` is `k` port calls. -/
abbrev Runs := List (Op × Nat)

/-- The calls, one by one. -/
def expand : Runs → List Op
  | [] => []
  | (o, k) :: rs => List.replicate k o ++ expand rs

theorem expand_append : ∀ a b : Runs, expand (a ++ b) = expand a ++ expand b
  | [], _ => rfl
  | (o, k) :: a, b => by simp [expand, expand_append a b]

theorem expand_ones : ∀ os : List Op, expand (os.map fun o => (o, 1)) = os
  | [] => rfl
  | o :: os => by simp [expand, expand_ones os]

theorem calls_split : ∀ (a b : List Op) {T T'' : Tape} {n : Nat}, Calls (a ++ b) T T'' n →
    ∃ T' n₁ n₂, Calls a T T' n₁ ∧ Calls b T' T'' n₂ ∧ n = n₁ + n₂
  | [], _, T, _, n, h => ⟨T, 0, n, ⟨rfl, rfl⟩, h, by omega⟩
  | _ :: a, b, _, _, _, ⟨U, m₁, m₂, hc, h, hn⟩ => by
    obtain ⟨T', n₁, n₂, h1, h2, rfl⟩ := calls_split a b h
    exact ⟨T', m₁ + n₁, n₂, ⟨U, m₁, n₁, hc, h1, rfl⟩, h2, by omega⟩

/-- The evaluator: the runs of calls `rs`, in order, on the word `w`.  If `closed`, the tape beyond `w` is blank;
otherwise it is not read, and the calls that reach it are returned (in order).  The result: the new word, the calls
passed on beyond it, and the number of steps (those beyond not counted). -/
def evo (closed : Bool) : Nat → Runs → Word → Option (Word × Runs × Nat)
  | 0, _, _ => none
  | _ + 1, [], w => some (w, [], 0)
  | f + 1, (_, 0) :: rs, w => evo closed f rs w
  | _ + 1, rs@(_ :: _), [] => if closed then none else some ([], rs, 0)
  | f + 1, (.V, k + 1) :: rs, t :: rest =>
    if t = LD then do
      let (r₁, p₁, n₁) ← evo closed f [(.V, 2 * (k + 1))] rest
      let (w₂, p₂, n₂) ← evo closed f rs (LD :: r₁)
      pure (w₂, p₁ ++ p₂, (k + 1) * 25 + n₁ + n₂)
    else if t = Lo then do
      let (r₁, p₁, n₁) ← evo closed f [(.V, k + 1)] rest
      let (w₂, p₂, n₂) ← evo closed f rs (Lo :: r₁)
      pure (w₂, p₁ ++ p₂, (k + 1) * 14 + n₁ + n₂)
    else if (t = L0 ∨ t = L1) ∧ (closed = false ∨ rest ≠ []) then do
      let b := if t = L1 then 1 else 0
      let (r₁, p₁, n₁) ← evo closed f [(.V, (b + (k + 1)) / 2)] rest
      let (w₂, p₂, n₂) ← evo closed f rs (dig ((b + (k + 1)) % 2) :: r₁)
      pure (w₂, p₁ ++ p₂, 8 * ((b + (k + 1)) / 2) + 3 * ((k + 1) - (b + (k + 1)) / 2) + n₁ + n₂)
    else do
      let (pre, os, k₁, n) ← law closed .V (t :: rest)
      let (w₁, p₁, n₁) ← evo closed f (os.map fun o => (o, 1)) ((t :: rest).drop n)
      let (w₂, p₂, n₂) ← evo closed f ((.V, k) :: rs) (pre ++ w₁)
      pure (w₂, p₁ ++ p₂, k₁ + n₁ + n₂)
  | f + 1, (.P, k + 1) :: rs, w@(_ :: _) => do
    let (pre, os, k₁, n) ← law closed .P w
    let (w₁, p₁, n₁) ← evo closed f (os.map fun o => (o, 1)) (w.drop n)
    let (w₂, p₂, n₂) ← evo closed f ((.P, k) :: rs) (pre ++ w₁)
    pure (w₂, p₁ ++ p₂, k₁ + n₁ + n₂)

/-- What a result of `evo` means: for every tape `R` beyond the word (blank if `closed`), if the calls passed on
take `R` to `R'`, the calls `rs` take the word followed by `R` to the new word followed by `R'`. -/
def OSpec (closed : Bool) (rs : Runs) (w w' : Word) (ps : Runs) (n : Nat) : Prop :=
  (closed = true → ps = []) ∧
  ∀ R, (closed = true → R = blank) → ∀ R' m, Calls (expand ps) R R' m →
    Calls (expand rs) (app w.flatten R) (app w'.flatten R') (n + m)

theorem ospec_seq {closed : Bool} {a b : Runs} {w w₁ w₂ : Word} {p₁ p₂ : Runs} {n₁ n₂ : Nat}
    (h₁ : OSpec closed a w w₁ p₁ n₁) (h₂ : OSpec closed b w₁ w₂ p₂ n₂) :
    OSpec closed (a ++ b) w w₂ (p₁ ++ p₂) (n₁ + n₂) := by
  refine ⟨fun hc => by rw [h₁.1 hc, h₂.1 hc]; rfl, fun R hR R' m hm => ?_⟩
  rw [expand_append] at hm ⊢
  obtain ⟨R₁, m₁, m₂, hm₁, hm₂, rfl⟩ := calls_split _ _ hm
  have hR₁ : closed = true → R₁ = blank := fun hc => by
    have := h₁.1 hc; subst this; obtain ⟨rfl, -⟩ := hm₁; exact hR hc
  have := calls_append _ _ (h₁.2 R hR R₁ m₁ hm₁) (h₂.2 R₁ hR₁ R' m₂ hm₂)
  rw [show n₁ + n₂ + (m₁ + m₂) = n₁ + m₁ + (n₂ + m₂) by omega]; exact this

theorem ospec_head {closed : Bool} {o : Op} {k : Nat} {rs : Runs} {w w' : Word} {ps : Runs} {n : Nat} :
    OSpec closed ((o, k) :: rs) w w' ps n ↔ OSpec closed ([(o, k)] ++ rs) w w' ps n := Iff.rfl

theorem evo_sound (closed : Bool) : ∀ (f : Nat) (rs : Runs) (w w' : Word) (ps : Runs) (n : Nat),
    evo closed f rs w = some (w', ps, n) → OSpec closed rs w w' ps n
  | 0, _, _, _, _, _, h => by simp [evo] at h
  | f + 1, [], w, w', ps, n, h => by
    simp only [evo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => rfl, fun R _ R' m hm => by obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, by omega⟩⟩
  | f + 1, (o, 0) :: rs, w, w', ps, n, h => by
    simp only [evo] at h
    have := evo_sound closed f rs w w' ps n h
    exact ⟨this.1, fun R hR R' m hm => by simpa [expand] using this.2 R hR R' m hm⟩
  | f + 1, (o, k + 1) :: rs, [], w', ps, n, h => by
    simp only [evo] at h
    split at h
    · cases h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨fun h' => absurd h' hc, fun R _ R' m hm => by simpa using hm⟩
  | f + 1, (.V, k + 1) :: rs, t :: rest, w', ps, n, h => by
    simp only [evo] at h
    split at h
    · rename_i hD; subst hD
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨⟨r₁, p₁, n₁⟩, h₁, ⟨w₂, p₂, n₂⟩, h₂, he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
      have s₁ := evo_sound closed f _ _ _ _ _ h₁
      have s₂ := evo_sound closed f _ _ _ _ _ h₂
      have s₀ : OSpec closed [(.V, k + 1)] (LD :: rest) (LD :: r₁) p₁ ((k + 1) * 25 + n₁) := by
        refine ⟨s₁.1, fun R hR R' m hm => ?_⟩
        have := calls_D (k + 1) (by simpa [expand] using s₁.2 R hR R' m hm)
        simp only [expand, List.append_nil, List.flatten_cons, ← app_app]
        rw [show (k + 1) * 25 + n₁ + m = (k + 1) * 25 + (n₁ + m) by omega]; exact this
      have := ospec_seq s₀ s₂
      rw [show (k + 1) * 25 + n₁ + n₂ = (k + 1) * 25 + n₁ + n₂ from rfl]; exact this
    · split at h
      · rename_i _ ho; subst ho
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨⟨r₁, p₁, n₁⟩, h₁, ⟨w₂, p₂, n₂⟩, h₂, he⟩ := h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
        have s₁ := evo_sound closed f _ _ _ _ _ h₁
        have s₂ := evo_sound closed f _ _ _ _ _ h₂
        have s₀ : OSpec closed [(.V, k + 1)] (Lo :: rest) (Lo :: r₁) p₁ ((k + 1) * 14 + n₁) := by
          refine ⟨s₁.1, fun R hR R' m hm => ?_⟩
          have := calls_o (k + 1) (by simpa [expand] using s₁.2 R hR R' m hm)
          simp only [expand, List.append_nil, List.flatten_cons, ← app_app]
          rw [show (k + 1) * 14 + n₁ + m = (k + 1) * 14 + (n₁ + m) by omega]; exact this
        exact ospec_seq s₀ s₂
      · split at h
        · rename_i _ _ hd
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
          obtain ⟨⟨r₁, p₁, n₁⟩, h₁, ⟨w₂, p₂, n₂⟩, h₂, he⟩ := h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
          have s₁ := evo_sound closed f _ _ _ _ _ h₁
          have s₂ := evo_sound closed f _ _ _ _ _ h₂
          have ht : t = dig (if t = L1 then 1 else 0) := by
            rcases hd.1 with rfl | rfl <;> decide
          have s₀ : OSpec closed [(.V, k + 1)] (t :: rest)
              (dig (((if t = L1 then 1 else 0) + (k + 1)) % 2) :: r₁) p₁
              (8 * (((if t = L1 then 1 else 0) + (k + 1)) / 2) +
                3 * ((k + 1) - ((if t = L1 then 1 else 0) + (k + 1)) / 2) + n₁) := by
            refine ⟨s₁.1, fun R hR R' m hm => ?_⟩
            have := calls_dig (k + 1) (if t = L1 then 1 else 0) (by split <;> omega)
              (by simpa [expand] using s₁.2 R hR R' m hm)
            rw [← ht] at this
            simp only [expand, List.append_nil, List.flatten_cons, ← app_app]
            rw [Nat.add_assoc]; exact this
          exact ospec_seq s₀ s₂
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
          obtain ⟨⟨pre, os, k₁, n'⟩, hl, ⟨w₁, p₁, n₁⟩, h₁, ⟨w₂, p₂, n₂⟩, h₂, he⟩ := h
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
          have s₁ := evo_sound closed f _ _ _ _ _ h₁
          have s₂ := evo_sound closed f _ _ _ _ _ h₂
          have s₀ : OSpec closed [(.V, 1)] (t :: rest) (pre ++ w₁) p₁ (k₁ + n₁) := by
            refine ⟨s₁.1, fun R hR R' m hm => ?_⟩
            have hc := s₁.2 R hR R' m hm
            rw [expand_ones] at hc
            have := law_sound hl hR hc
            rw [List.flatten_append, ← app_app]
            rw [show k₁ + n₁ + m = k₁ + (n₁ + m) by omega]
            exact calls_one this
          have := ospec_seq s₀ s₂
          have e : ([(Op.V, 1)] ++ (Op.V, k) :: rs : Runs) = [(.V, 1)] ++ [(.V, k)] ++ rs := rfl
          refine ⟨this.1, fun R hR R' m hm => ?_⟩
          have := this.2 R hR R' m hm
          simpa [expand, List.replicate_succ] using this
  | f + 1, (.P, k + 1) :: rs, t :: rest, w', ps, n, h => by
    simp only [evo] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨pre, os, k₁, n'⟩, hl, ⟨w₁, p₁, n₁⟩, h₁, ⟨w₂, p₂, n₂⟩, h₂, he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    have s₁ := evo_sound closed f _ _ _ _ _ h₁
    have s₂ := evo_sound closed f _ _ _ _ _ h₂
    have s₀ : OSpec closed [(.P, 1)] (t :: rest) (pre ++ w₁) p₁ (k₁ + n₁) := by
      refine ⟨s₁.1, fun R hR R' m hm => ?_⟩
      have hc := s₁.2 R hR R' m hm
      rw [expand_ones] at hc
      have := law_sound hl hR hc
      rw [List.flatten_append, ← app_app]
      rw [show k₁ + n₁ + m = k₁ + (n₁ + m) by omega]
      exact calls_one this
    have := ospec_seq s₀ s₂
    refine ⟨this.1, fun R hR R' m hm => ?_⟩
    have := this.2 R hR R' m hm
    simpa [expand, List.replicate_succ] using this

/-! ## Rounds -/

/-- The tape at the left end at the start of a round: `0^inf C> 0 w`. -/
def Kc (w : Word) : Config := ⟨blank, cons false (tape w), .C⟩

/-- Fuel for the evaluator. -/
def evFuel : Nat := 10000000

/-- One round: the window `0 t` (with three blank cells on its left) for the first piece `t`, run until the head is
on the leftmost of those cells in state C, then its calls on the rest. -/
def round : Word → Option (Word × Nat)
  | [] => none
  | t :: rest =>
    match crun winFuel true false ⟨[false, false, false], false :: t, .C⟩ with
    | some (false :: u, os, k) =>
      (evo true evFuel (os.map fun o => (o, 1)) rest).map fun x => (tok u ++ x.1, k + x.2.2)
    | _ => none

theorem round_sound {w w' : Word} {n : Nat} (h : round w = some (w', n)) : steps n (Kc w) = some (Kc w') := by
  match w, h with
  | t :: rest, h =>
    simp only [round] at h
    split at h
    · rename_i u os k hrun
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨w₁, p₁, n₁⟩, h₁, he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have s₁ := evo_sound true _ _ _ _ _ _ h₁
      have hp := s₁.1 rfl; subst hp
      have hc := s₁.2 blank (fun _ => rfl) blank 0 ⟨rfl, rfl⟩
      rw [expand_ones, Nat.add_zero] at hc
      have := crun_sound winFuel true false _ _ os k hrun (tape rest) (by simp) (tape w₁) n₁ hc blank
      simp only [over, Fin', app_cons, app_nil, cons_false_blank, ite_true] at this
      rw [Kc, Kc, tape_cons, tape_append, tok_flatten]
      exact this
    · cases h

/-- `r` rounds, with the steps added to `a`. -/
def rounds : Nat → Word → Nat → Option (Word × Nat)
  | 0, w, a => some (w, a)
  | r + 1, w, a =>
    match round w with
    | none => none
    | some (w', n) => rounds r w' (a + n)

theorem rounds_sound : ∀ (r : Nat) {w w' : Word} {a n : Nat}, rounds r w a = some (w', n) →
    ∀ {t : Nat}, steps t init = some (Kc w) → steps (t + (n - a)) init = some (Kc w') ∧ a ≤ n
  | 0, w, w', a, n, h, t, ht => by
    simp only [rounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simpa using ht
  | r + 1, w, w', a, n, h, t, ht => by
    simp only [rounds] at h
    split at h
    · cases h
    · rename_i w₁ n₁ hr
      have h1 := steps_seq trans ht (round_sound hr)
      obtain ⟨h2, h3⟩ := rounds_sound r h h1
      refine ⟨?_, by omega⟩
      rw [show t + (n - a) = t + n₁ + (n - (a + n₁)) by omega]; exact h2

/-- The first round starts at step 54, with the word `1110 1110 000 01`. -/
def w0 : Word := [LD, LD, L0, [false, true]]

theorem start_fin : fsteps 54 (FCfg.blank .A) = some ⟨[], false :: w0.flatten, .C⟩ := by decide

theorem start : steps 54 init = some (Kc w0) := blank_reaches trans start_fin

/-- If `r` rounds from the start succeed, the machine runs `54 + n` steps without halting. -/
theorem no_halt_of_rounds {r : Nat} {w : Word} {n : Nat} (h : rounds r w0 0 = some (w, n)) :
    steps (54 + n) init ≠ none := by
  have := (rounds_sound r h start).1
  rw [Nat.sub_zero] at this; rw [this]; simp

/-- Merge neighbouring runs of the same call and drop empty runs. -/
def norm : Runs → Runs
  | [] => []
  | (o, k) :: rs =>
    if k = 0 then norm rs else
    match norm rs with
    | (o', k') :: rs' => if o = o' then (o, k + k') :: rs' else (o, k) :: (o', k') :: rs'
    | [] => [(o, k)]

theorem expand_norm : ∀ rs : Runs, expand (norm rs) = expand rs
  | [] => rfl
  | (o, k) :: rs => by
    simp only [norm]
    split
    · rename_i hk; subst hk; simp [expand, expand_norm rs]
    · have ih := expand_norm rs
      split
      · rename_i o' k' rs' he
        rw [he] at ih
        split
        · rename_i ho; subst ho
          simp only [expand] at ih ⊢
          rw [← ih, ← List.append_assoc, List.replicate_append_replicate]
        · simp only [expand] at ih ⊢; rw [ih]
      · rename_i he
        rw [he] at ih
        simp only [expand] at ih ⊢; rw [← ih]

/-! ## Rounds with frozen stretches

The left part of the word stops changing (README, "100,000 rounds"): a stretch `s` that the calls coming into it
leave unchanged, passing the same calls on, does so in every later round.  Such a stretch is checked once, with the
tape beyond it unread (`evo false`), and then skipped: a round costs only the rest. -/

/-- A frozen stretch: the calls `inR` coming in leave `s` unchanged, pass `outR` on, and take `c` steps in `s`. -/
structure Seg where
  s : Word
  inR : Runs
  outR : Runs
  c : Nat
  ok : evo false evFuel inR s = some (s, outR, c)

/-- The word of a chain of stretches. -/
def chainWord : List Seg → Word
  | [] => []
  | g :: gs => g.s ++ chainWord gs

/-- Pass the calls `cur` along a chain: the calls that come out at its end, and the steps in the chain. -/
def walk : List Seg → Runs → Option (Runs × Nat)
  | [], cur => some (cur, 0)
  | g :: gs, cur =>
    if g.inR = cur then (walk gs (norm g.outR)).map fun x => (x.1, g.c + x.2) else none

theorem walk_sound : ∀ (gs : List Seg) {cur out : Runs} {c : Nat}, walk gs cur = some (out, c) →
    ∀ R R' m, Calls (expand out) R R' m →
      Calls (expand cur) (app (chainWord gs).flatten R) (app (chainWord gs).flatten R') (c + m)
  | [], cur, out, c, h, R, R', m, hm => by
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simpa [chainWord] using hm
  | g :: gs, cur, out, c, h, R, R', m, hm => by
    simp only [walk] at h
    split at h
    · rename_i he
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, c'⟩, h₁, hx⟩ := h
      simp only [Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
      have h2 := walk_sound gs h₁ R R' m hm
      rw [expand_norm] at h2
      have h3 := (evo_sound false _ _ _ _ _ _ g.ok).2 _ (fun e => by cases e) _ _ h2
      subst he
      simp only [chainWord, List.flatten_append, ← app_app]
      rw [show g.c + c' + m = g.c + (c' + m) by omega]; exact h3
    · cases h

/-- The state of the fast rounds: the first piece, the frozen chain and the active rest. -/
structure FState where
  t : List Bool
  gs : List Seg
  z : Word

/-- The word of a state. -/
def FState.word (q : FState) : Word := q.t :: (chainWord q.gs ++ q.z)

/-- One round on a state; the first piece must come back unchanged. -/
def fround (q : FState) : Option (FState × Nat) :=
  match crun winFuel true false ⟨[false, false, false], false :: q.t, .C⟩ with
  | some (false :: u, os, k) =>
    if tok u = [q.t] then
      match walk q.gs (os.map fun o => (o, 1)) with
      | some (cur, c) => (evo true evFuel cur q.z).map fun x => (⟨q.t, q.gs, x.1⟩, k + c + x.2.2)
      | none => none
    else none
  | _ => none

theorem fround_sound {q q' : FState} {n : Nat} (h : fround q = some (q', n)) :
    steps n (Kc q.word) = some (Kc q'.word) := by
  obtain ⟨t, gs, z⟩ := q
  simp only [fround] at h
  split at h
  · rename_i u os k hrun
    split at h
    · rename_i hu
      split at h
      · rename_i cur c hw
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨z', p, n'⟩, h₁, he⟩ := h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        have s₁ := evo_sound true _ _ _ _ _ _ h₁
        have hp := s₁.1 rfl; subst hp
        have hz := s₁.2 blank (fun _ => rfl) blank 0 ⟨rfl, rfl⟩
        have hc := walk_sound gs hw _ _ _ hz
        rw [expand_ones, Nat.add_zero] at hc
        have := crun_sound winFuel true false _ _ os k hrun _ (by simp) _ _ hc blank
        simp only [over, Fin', app_cons, app_nil, cons_false_blank, ite_true] at this
        have hu' : u = t := by
          have := tok_flatten u; rw [hu] at this; simpa using this.symm
        subst hu'
        simp only [FState.word, Kc, tape, List.flatten_cons, List.flatten_append, ← app_app]
        rw [show k + c + n' = k + (c + n') by omega]; exact this
      · cases h
    · cases h
  · cases h

/-- Try to freeze the first `m` pieces of the active rest. -/
def tryFreeze (q : FState) (m : Nat) : Option FState :=
  if m < q.z.length then
    match walk q.gs [(.P, 1)] with
    | some (cur, _) =>
      match h : evo false evFuel cur (q.z.take m) with
      | some (s', outR, c) =>
        if hs : s' = q.z.take m then
          some ⟨q.t, q.gs ++ [⟨q.z.take m, cur, outR, c, by rw [h, hs]⟩], q.z.drop m⟩
        else none
      | none => none
    | none => none
  else none

theorem chainWord_append : ∀ (a b : List Seg), chainWord (a ++ b) = chainWord a ++ chainWord b
  | [], _ => rfl
  | g :: a, b => by simp [chainWord, chainWord_append a b]

theorem tryFreeze_word {q q' : FState} {m : Nat} (h : tryFreeze q m = some q') : q'.word = q.word := by
  simp only [tryFreeze] at h
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h
          simp [FState.word, chainWord_append, chainWord]
        · cases h
      · cases h
    · cases h
  · cases h

/-- The digits at the end of the active rest (before its last piece). -/
def endDigits (z : Word) : Nat :=
  ((z.dropLast.reverse.takeWhile fun t => t = L0 ∨ t = L1)).length

/-- Freeze as `c/rounds.cpp` does: the largest of `m = 9/10, then 7/8 of that, ...` of the non-digit part that
works. -/
def freeze (q : FState) : FState :=
  go 64 ((q.z.length - endDigits q.z) * 9 / 10)
where
  go : Nat → Nat → FState
    | 0, _ => q
    | f + 1, m => if m ≤ 20 then q else
      match tryFreeze q m with
      | some q' => q'
      | none => go f (m * 7 / 8)

theorem freeze_word (q : FState) : (freeze q).word = q.word := by
  unfold freeze
  generalize (q.z.length - endDigits q.z) * 9 / 10 = m
  induction 64 generalizing m with
  | zero => rfl
  | succ f ih =>
    simp only [freeze.go]
    split
    · rfl
    · split
      · rename_i q' h; exact tryFreeze_word h
      · exact ih _

/-- `r` fast rounds, freezing every 100 rounds, with the steps added to `a`. -/
def frounds : Nat → Nat → FState → Nat → Option (FState × Nat)
  | 0, _, q, a => some (q, a)
  | r + 1, i, q, a =>
    match fround q with
    | none => none
    | some (q', n) =>
      let q'' := if (i + 1) % 100 = 0 then freeze q' else q'
      frounds r (i + 1) q'' (a + n)

theorem frounds_sound : ∀ (r i : Nat) {q q' : FState} {a n : Nat}, frounds r i q a = some (q', n) →
    ∀ {t : Nat}, steps t init = some (Kc q.word) → steps (t + (n - a)) init = some (Kc q'.word) ∧ a ≤ n
  | 0, _, q, q', a, n, h, t, ht => by
    simp only [frounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simpa using ht
  | r + 1, i, q, q', a, n, h, t, ht => by
    simp only [frounds] at h
    split at h
    · cases h
    · rename_i q₁ n₁ hr
      have h1 := steps_seq trans ht (fround_sound hr)
      have hw : (if (i + 1) % 100 = 0 then freeze q₁ else q₁).word = q₁.word := by
        split
        · exact freeze_word q₁
        · rfl
      rw [← hw] at h1
      obtain ⟨h2, h3⟩ := frounds_sound r (i + 1) h h1
      refine ⟨?_, by omega⟩
      rw [show t + (n - a) = t + n₁ + (n - (a + n₁)) by omega]; exact h2

/-- The start as a state. -/
def q0 : FState := ⟨LD, [], [LD, L0, [false, true]]⟩

/-- If `r` fast rounds from the start succeed, the machine runs `54 + n` steps without halting. -/
theorem no_halt_of_frounds {r : Nat} {q : FState} {n : Nat} (h : frounds r 0 q0 0 = some (q, n)) :
    steps (54 + n) init ≠ none := by
  have := (frounds_sound r 0 h (t := 54) start).1
  rw [Nat.sub_zero] at this; rw [this]; simp

end H147183
