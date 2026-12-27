import TM.Fin

/-!
# Closed sets given by two deterministic automata, for large certificates

The same method as `TM/CTL.lean`, arranged so that sets of many millions of abstract configurations can be checked by
`native_decide`.  Each side of the head is read from the blank far end toward the head by a *deterministic* automaton
(`Dfa`: a table; state 0 is the blank tape).  An abstract configuration is `(s, h, ql, qr)`: head state, head symbol,
the state of the left automaton after the cells left of the head, the state of the right one after the cells right of it.

* `Dfa.preds p q b`: moving onto a cell undoes one step of an automaton, so the possible earlier states of `q` are
  looked up in a table `P`; `Dfa.predsOk` checks that no edge is missing from it.
* `closed`: for a set `mem` (any Boolean function), every member has a transition (no halt), and every successor is a
  member.  `not_halts`: then the machine does not halt from a configuration of the set.
* `run`: the set is computed here (`saturate`, unverified: only its result is checked) from a configuration reached after
  `n` steps, so a certificate file holds just the two automata.  `run_not_halts` is its soundness for blank tape.
-/

namespace TM.DfaPair

/-- `f` holds below `n` (a loop, so it needs no stack). -/
@[specialize] def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_spec {f : Nat → Bool} : ∀ {n : Nat}, allBelow f n = true → ∀ i, i < n → f i = true
  | n + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    · exact allBelow_spec h.2 i (by omega)

/-- A deterministic automaton with states below `n`: `tab` holds the next state of `q` on `b` at `2 q + b`. -/
structure Dfa where
  n : Nat
  tab : Array Nat

@[inline] def Dfa.next (A : Dfa) (q : Nat) (b : Bool) : Nat := A.tab.getD (2 * q + b.toNat) 0

/-- State 0 stays put on blank cells, and the states are below `n`. -/
def Dfa.ok (A : Dfa) : Bool :=
  decide (0 < A.n) && A.next 0 false == 0 &&
    allBelow (fun q => decide (A.next q false < A.n) && decide (A.next q true < A.n)) A.n

/-- The state after a half tape, given nearest cell first (so it is read from its end). -/
def Dfa.cls (A : Dfa) : List Bool → Nat
  | [] => 0
  | b :: w => A.next (A.cls w) b

/-- Every edge is in the table of predecessors. -/
def Dfa.predsOk (A : Dfa) (P : Nat → List (Nat × Bool)) : Bool :=
  allBelow (fun q => (P (A.next q false)).contains (q, false) && (P (A.next q true)).contains (q, true)) A.n

/-- The half tape `t` (finitely many 1s) takes the automaton to `q`. -/
def Is (A : Dfa) (t : Tape) (q : Nat) : Prop := ∃ w, t = app w blank ∧ A.cls w = q

section
variable {A : Dfa} (hA : A.ok = true)
include hA

theorem next_lt {q : Nat} (hq : q < A.n) (b : Bool) : A.next q b < A.n := by
  simp only [Dfa.ok, Bool.and_eq_true] at hA
  have h := allBelow_spec hA.2 q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases b
  · exact h.1
  · exact h.2

theorem cls_lt : ∀ w, A.cls w < A.n
  | [] => by
    simp only [Dfa.ok, Bool.and_eq_true, decide_eq_true_eq] at hA
    exact hA.1.1
  | b :: w => next_lt hA (cls_lt w) b

theorem Is.lt {t : Tape} {q : Nat} (h : Is A t q) : q < A.n := by
  obtain ⟨w, _, rfl⟩ := h
  exact cls_lt hA w

theorem Is.pop {t : Tape} {q : Nat} (h : Is A t q) : ∃ p, Is A (tail t) p ∧ A.next p (t 0) = q := by
  obtain ⟨w, rfl, rfl⟩ := h
  cases w with
  | nil =>
    simp only [Dfa.ok, Bool.and_eq_true, beq_iff_eq] at hA
    exact ⟨0, ⟨[], rfl, rfl⟩, hA.1.2⟩
  | cons b w => exact ⟨A.cls w, ⟨w, rfl, rfl⟩, rfl⟩

end

theorem mem_preds {A : Dfa} {P : Nat → List (Nat × Bool)} (hP : A.predsOk P = true) {p : Nat} (hp : p < A.n) (b : Bool) :
    (p, b) ∈ P (A.next p b) := by
  have h := allBelow_spec hP p hp
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  cases b
  · exact h.1
  · exact h.2

theorem Is.push {A : Dfa} {t : Tape} {q : Nat} (h : Is A t q) (b : Bool) : Is A (cons b t) (A.next q b) := by
  obtain ⟨w, rfl, rfl⟩ := h
  exact ⟨b :: w, rfl, rfl⟩

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (L R : Dfa) (PL PR : Nat → List (Nat × Bool))
  (mem : Q → Bool → Nat → Nat → Bool)

/-- The successors of one abstract configuration are in the set, and it does not halt. -/
@[specialize] def okAt (s : Q) (h : Bool) (ql qr : Nat) : Bool :=
  match δ s h with
  | none => false
  | some (w, .R, s') =>
    let ql' := L.next ql w
    (PR qr).all fun e => mem s' e.2 ql' e.1
  | some (w, .L, s') =>
    let qr' := R.next qr w
    (PL ql).all fun e => mem s' e.2 e.1 qr'

/-- The whole test; `qs` lists the states. -/
@[specialize] def closed (qs : List Q) : Bool :=
  L.ok && R.ok && L.predsOk PL && R.predsOk PR &&
    qs.all fun s => [false, true].all fun h =>
      allBelow (fun ql => allBelow (fun qr => !mem s h ql qr || okAt δ L R PL PR mem s h ql qr) R.n) L.n

/-- The configurations the set stands for. -/
def Inv (c : Cfg Q) : Prop := ∃ ql qr, Is L c.l ql ∧ Is R (tail c.r) qr ∧ mem c.st (c.r 0) ql qr = true

variable {δ L R PL PR mem}

theorem inv_step {qs : List Q} (hqs : ∀ s, s ∈ qs) (H : closed δ L R PL PR mem qs = true) {c : Cfg Q}
    (hc : Inv L R mem c) : ∃ c', step δ c = some c' ∧ Inv L R mem c' := by
  obtain ⟨ql, qr, hl, hr, hm⟩ := hc
  simp only [closed, Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨hL, hR⟩, hPL⟩, hPR⟩, H⟩ := H
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 H c.st (hqs _)) (c.r 0) (by cases c.r 0 <;> simp)
  have h2 := allBelow_spec (allBelow_spec h1 ql (hl.lt hL)) qr (hr.lt hR)
  rw [hm] at h2
  simp only [Bool.not_true, Bool.false_or, okAt] at h2
  unfold step
  cases hδ : δ c.st (c.r 0) with
  | none => rw [hδ] at h2; cases h2
  | some t =>
    obtain ⟨w, d, s'⟩ := t
    rw [hδ] at h2
    cases d with
    | R =>
      obtain ⟨p, hp, e⟩ := hr.pop hR
      have h3 := List.all_eq_true.1 h2 (p, tail c.r 0) (e ▸ mem_preds hPR (hp.lt hR) _)
      exact ⟨_, rfl, L.next ql w, p, hl.push w, hp, h3⟩
    | L =>
      obtain ⟨p, hp, e⟩ := hl.pop hL
      have h3 := List.all_eq_true.1 h2 (p, c.l 0) (e ▸ mem_preds hPL (hp.lt hL) _)
      exact ⟨_, rfl, p, R.next qr w, hp, hr.push w, h3⟩

/-- A closed set without halts: the machine does not halt from any configuration in it. -/
theorem not_halts {qs : List Q} (hqs : ∀ s, s ∈ qs) (H : closed δ L R PL PR mem qs = true) {c : Cfg Q}
    (hc : Inv L R mem c) : ¬ Halts δ c := by
  apply not_halts_of_forall
  intro n
  have key : ∀ n (c : Cfg Q), Inv L R mem c → ∃ c', steps δ n c = some c' := by
    intro n
    induction n with
    | zero => intro c _; exact ⟨c, rfl⟩
    | succ n ih =>
      intro c hc
      obtain ⟨d, hd, hi⟩ := inv_step hqs H hc
      obtain ⟨c', h'⟩ := ih d hi
      exact ⟨c', by rw [steps_succ_of_step δ n hd]; exact h'⟩
  exact key n c hc

/-! ## Computing the set -/

/-- All edges, grouped by their target. -/
def Dfa.predTable (A : Dfa) : Array (List (Nat × Bool)) :=
  (List.range A.n).foldl (fun T q =>
    let T := T.modify (A.next q false) ((q, false) :: ·)
    T.modify (A.next q true) ((q, true) :: ·)) (Array.replicate A.n [])

/-- The place of an abstract configuration in a table with one byte for each. -/
@[inline] def code (idx : Q → Nat) (nl nr : Nat) (s : Q) (h : Bool) (ql qr : Nat) : Nat :=
  ((2 * idx s + h.toNat) * nl + ql) * nr + qr

/-- Depth-first closure; `todo` holds the codes still to be expanded, `T` marks the members. Unverified. -/
@[specialize] def saturate (δ : Q → Bool → Option (Bool × Dir × Q)) (L R : Dfa) (PL PR : Array (List (Nat × Bool)))
    (idx : Q → Nat) (st : Nat → Q) : Nat → Array Nat → ByteArray → ByteArray
  | 0, _, T => T
  | fuel + 1, todo, T =>
    if h : 0 < todo.size then
      let k := todo[todo.size - 1]
      let todo := todo.pop
      let qr := k % R.n
      let k := k / R.n
      let ql := k % L.n
      let k := k / L.n
      let add := fun (x : Array Nat × ByteArray) (i : Nat) =>
        if x.2.get! i == 0 then (x.1.push i, x.2.set! i 1) else x
      match δ (st (k / 2)) (k % 2 == 1) with
      | none => T
      | some (w, .R, s') =>
        let ql' := L.next ql w
        let x := (PR.getD qr []).foldl (fun x e => add x (code idx L.n R.n s' e.2 ql' e.1)) (todo, T)
        saturate δ L R PL PR idx st fuel x.1 x.2
      | some (w, .L, s') =>
        let qr' := R.next qr w
        let x := (PL.getD ql []).foldl (fun x e => add x (code idx L.n R.n s' e.2 e.1 qr')) (todo, T)
        saturate δ L R PL PR idx st fuel x.1 x.2
    else T

/-- The set from the configuration reached after `n` steps from blank tape in state `q`, and the test on it.
`qs` lists the states; `idx` numbers them from 0 and `st` is its inverse (nothing about these two has to be proved: a wrong
numbering can only make the test fail). For speed, compile the file that defines the certificate as `run` applied to the
machine (`tools/lean/check_native.sh`, its MODULE argument), so that the loops are specialized to it. -/
@[specialize] def run (δ : Q → Bool → Option (Bool × Dir × Q)) (L R : Dfa) (qs : List Q) (idx : Q → Nat) (st : Nat → Q)
    (q : Q) (n : Nat) : Bool :=
  match fsteps δ n (FCfg.blank q) with
  | none => false
  | some c =>
    let PL := L.predTable
    let PR := R.predTable
    let size := 2 * qs.length * L.n * R.n
    let i := code idx L.n R.n c.st (c.r.headD false) (L.cls c.l) (R.cls c.r.tail)
    let T := saturate δ L R PL PR idx st (size + 1) #[i]
      ((ByteArray.mk (Array.replicate size 0)).set! i 1)
    let mem := fun s h ql qr => T.get! (code idx L.n R.n s h ql qr) != 0
    mem c.st (c.r.headD false) (L.cls c.l) (R.cls c.r.tail) &&
      closed δ L R (fun k => PL.getD k []) (fun k => PR.getD k []) mem qs

theorem run_not_halts {qs : List Q} (hqs : ∀ s, s ∈ qs) {idx : Q → Nat} {st : Nat → Q} {q : Q} {n : Nat}
    (H : run δ L R qs idx st q n = true) : ¬ Halts δ (blankCfg q) := by
  unfold run at H
  cases hc : fsteps δ n (FCfg.blank q) with
  | none => rw [hc] at H; cases H
  | some c =>
    rw [hc] at H
    simp only [Bool.and_eq_true] at H
    have hr := blank_reaches δ hc
    have hN : ¬ Halts δ c.toCfg := by
      refine not_halts hqs H.2 ⟨L.cls c.l, R.cls c.r.tail, ⟨c.l, rfl, rfl⟩, ⟨c.r.tail, ?_, rfl⟩, ?_⟩
      · exact app_tail c.r
      · show _ = true
        have e : c.toCfg.r 0 = c.r.headD false := app_head c.r
        rw [e]
        exact H.1
    rintro ⟨m, d, h1, h2⟩
    by_cases hmn : m < n
    · obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
      rw [steps_halt δ h1 h2 k] at hr
      cases hr
    · obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
      refine hN ⟨k, d, ?_, h2⟩
      have key : ∀ (a b : Nat) (c c' : Cfg Q), steps δ a c = some c' → steps δ (a + b) c = steps δ b c' := by
        intro a
        induction a with
        | zero => intro b c c' h; simp only [steps_zero, Option.some.injEq] at h; subst h; simp
        | succ a ih =>
          intro b c c' h
          cases hs : step δ c with
          | none => simp [steps, hs] at h
          | some x =>
            rw [steps_succ_of_step δ a hs] at h
            rw [show a + 1 + b = (a + b) + 1 by omega, steps_succ_of_step δ (a + b) hs]
            exact ih b x c' h
      rw [← key n k _ _ hr]
      exact h1

/-- A table written as text: the numbers separated by single spaces. -/
def Dfa.ofString (s : String) : Dfa :=
  let a := (s.foldl (fun (x : Array Nat × Nat) ch =>
    if ch == ' ' then (x.1.push x.2, 0) else (x.1, 10 * x.2 + (ch.toNat - 48))) (#[], 0))
  let t := a.1.push a.2
  ⟨t.size / 2, t⟩

end TM.DfaPair
