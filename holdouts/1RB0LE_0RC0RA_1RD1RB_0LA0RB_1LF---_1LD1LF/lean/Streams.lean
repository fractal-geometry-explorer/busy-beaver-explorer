import GroupBound

/-!
# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the groups get stuck only when an r reaches the left end

`Groups.lean` proves that a halt needs the chain of groups to get stuck. Here: from `groupStart` on, a round has no
case only if the long unit is used up or an r reaches the last group (or goes beyond it). The letters that the
table leaves out (an r at a group that holds one, b twice in a row at the left end) never come.

The proof is the closure of `py/group_streams.py`, checked by the kernel. Every boundary between groups gets the last
three letters that crossed it (a ghost history, not part of the state). The tables list the 4-letter words that cross
boundaries (`tW`), the triples (letters into a group, its b and whether it holds an r, letters out of it, first or
not) (`tR`), the pairs of histories on the two sides of a boundary (`tB`; they differ once a group between them has
vanished), the vanished groups (`tV`) and the left end with its history (`tE`). `chk` checks that they are closed.
-/

namespace H72026.Sweep

/-! ## Histories and tables -/

/-- The last three letters that crossed a boundary. -/
abbrev Hi := GL × GL × GL

def push (h : Hi) (z : GL) : Hi := (h.2.1, h.2.2, z)

def pushw : Hi → List GL → Hi
  | h, [] => h
  | h, z :: o => pushw (push h z) o

def tW : List (Hi × GL) := [((.a, .a, .b), .a), ((.a, .a, .b), .r), ((.a, .b, .a), .a), ((.a, .b, .a), .b), ((.a, .b, .a), .r), ((.a, .b, .r), .a), ((.a, .b, .r), .b), ((.a, .r, .a), .a), ((.a, .r, .a), .b), ((.a, .r, .a), .r), ((.b, .a, .a), .b), ((.b, .a, .b), .a), ((.b, .a, .b), .r), ((.b, .a, .r), .a), ((.b, .r, .a), .b), ((.b, .r, .b), .a), ((.b, .r, .b), .r), ((.r, .a, .a), .b), ((.r, .a, .b), .a), ((.r, .a, .b), .r), ((.r, .a, .r), .a), ((.r, .b, .a), .a), ((.r, .b, .a), .b), ((.r, .b, .a), .r), ((.r, .b, .r), .b)]

def tR : List (Hi × (Nat × Bool) × Hi × Bool) := [((.a, .a, .b), (0, false), (.a, .a, .b), false), ((.a, .a, .b), (0, false), (.r, .a, .b), false), ((.a, .a, .b), (1, false), (.a, .a, .b), false), ((.a, .a, .b), (1, false), (.r, .a, .b), false), ((.a, .a, .b), (2, false), (.a, .a, .b), false), ((.a, .a, .b), (2, false), (.r, .a, .b), false), ((.a, .a, .b), (3, false), (.a, .a, .b), false), ((.a, .b, .a), (0, false), (.a, .b, .a), false), ((.a, .b, .a), (0, false), (.r, .b, .a), false), ((.a, .b, .a), (1, false), (.a, .b, .a), false), ((.a, .b, .a), (1, false), (.r, .b, .a), false), ((.a, .b, .a), (2, false), (.a, .b, .a), false), ((.a, .b, .a), (2, false), (.r, .b, .a), false), ((.a, .b, .a), (3, false), (.a, .b, .a), false), ((.a, .b, .r), (0, true), (.a, .b, .a), false), ((.a, .b, .r), (0, true), (.a, .b, .a), true), ((.a, .b, .r), (0, true), (.r, .b, .a), false), ((.a, .b, .r), (0, true), (.r, .b, .a), true), ((.a, .b, .r), (1, true), (.a, .b, .a), false), ((.a, .b, .r), (1, true), (.a, .b, .a), true), ((.a, .b, .r), (1, true), (.r, .b, .a), false), ((.a, .b, .r), (1, true), (.r, .b, .a), true), ((.a, .b, .r), (2, true), (.a, .b, .a), false), ((.a, .b, .r), (2, true), (.a, .b, .a), true), ((.a, .b, .r), (2, true), (.r, .b, .a), false), ((.a, .b, .r), (2, true), (.r, .b, .a), true), ((.a, .b, .r), (3, true), (.a, .b, .a), false), ((.a, .b, .r), (3, true), (.a, .b, .a), true), ((.a, .r, .a), (0, false), (.a, .b, .r), false), ((.a, .r, .a), (1, false), (.a, .b, .r), false), ((.a, .r, .a), (2, false), (.a, .b, .r), false), ((.b, .a, .a), (0, false), (.b, .a, .a), false), ((.b, .a, .a), (0, false), (.r, .a, .a), false), ((.b, .a, .a), (1, false), (.b, .a, .a), false), ((.b, .a, .a), (1, false), (.r, .a, .a), false), ((.b, .a, .a), (2, false), (.b, .a, .a), false), ((.b, .a, .a), (2, false), (.r, .a, .a), false), ((.b, .a, .a), (3, false), (.b, .a, .a), false), ((.b, .a, .a), (3, false), (.r, .a, .a), false), ((.b, .a, .b), (0, false), (.b, .a, .b), false), ((.b, .a, .b), (0, false), (.b, .a, .b), true), ((.b, .a, .b), (0, false), (.r, .a, .b), false), ((.b, .a, .b), (0, false), (.r, .a, .b), true), ((.b, .a, .b), (1, false), (.b, .a, .b), false), ((.b, .a, .b), (1, false), (.b, .a, .b), true), ((.b, .a, .b), (1, false), (.r, .a, .b), false), ((.b, .a, .b), (1, false), (.r, .a, .b), true), ((.b, .a, .b), (2, false), (.b, .a, .b), false), ((.b, .a, .b), (2, false), (.b, .a, .b), true), ((.b, .a, .b), (2, false), (.r, .a, .b), false), ((.b, .a, .b), (2, false), (.r, .a, .b), true), ((.b, .a, .b), (3, false), (.b, .a, .b), false), ((.b, .a, .b), (3, false), (.b, .a, .b), true), ((.b, .a, .b), (3, false), (.r, .a, .b), false), ((.b, .a, .b), (3, false), (.r, .a, .b), true), ((.b, .a, .r), (0, true), (.b, .a, .a), false), ((.b, .a, .r), (0, true), (.r, .a, .a), false), ((.b, .a, .r), (1, true), (.b, .a, .a), false), ((.b, .a, .r), (1, true), (.r, .a, .a), false), ((.b, .a, .r), (2, true), (.b, .a, .a), false), ((.b, .a, .r), (2, true), (.r, .a, .a), false), ((.b, .a, .r), (3, true), (.b, .a, .a), false), ((.b, .a, .r), (3, true), (.r, .a, .a), false), ((.b, .r, .a), (0, false), (.a, .b, .r), false), ((.b, .r, .a), (1, false), (.a, .b, .r), false), ((.b, .r, .a), (2, false), (.a, .b, .r), false), ((.b, .r, .b), (0, false), (.b, .a, .r), false), ((.b, .r, .b), (0, false), (.b, .a, .r), true), ((.b, .r, .b), (0, false), (.r, .a, .r), false), ((.b, .r, .b), (0, false), (.r, .a, .r), true), ((.b, .r, .b), (1, false), (.b, .a, .r), false), ((.b, .r, .b), (1, false), (.b, .a, .r), true), ((.b, .r, .b), (1, false), (.r, .a, .r), false), ((.b, .r, .b), (1, false), (.r, .a, .r), true), ((.b, .r, .b), (2, false), (.b, .a, .r), false), ((.b, .r, .b), (2, false), (.b, .a, .r), true), ((.b, .r, .b), (2, false), (.r, .a, .r), false), ((.b, .r, .b), (2, false), (.r, .a, .r), true), ((.b, .r, .b), (3, false), (.b, .a, .r), false), ((.b, .r, .b), (3, false), (.b, .a, .r), true), ((.b, .r, .b), (3, false), (.r, .a, .r), false), ((.b, .r, .b), (3, false), (.r, .a, .r), true), ((.b, .r, .r), (0, true), (.a, .b, .r), true), ((.b, .r, .r), (1, true), (.a, .b, .r), true), ((.b, .r, .r), (2, true), (.a, .b, .r), true), ((.r, .a, .a), (0, false), (.b, .r, .a), false), ((.r, .a, .a), (1, false), (.b, .r, .a), false), ((.r, .a, .a), (2, false), (.b, .r, .a), false), ((.r, .a, .b), (0, false), (.b, .r, .b), false), ((.r, .a, .b), (0, false), (.b, .r, .b), true), ((.r, .a, .b), (1, false), (.b, .r, .b), false), ((.r, .a, .b), (1, false), (.b, .r, .b), true), ((.r, .a, .b), (2, false), (.b, .r, .b), false), ((.r, .a, .b), (2, false), (.b, .r, .b), true), ((.r, .a, .r), (0, true), (.b, .r, .a), false), ((.r, .a, .r), (1, true), (.b, .r, .a), false), ((.r, .a, .r), (2, true), (.b, .r, .a), false), ((.r, .b, .a), (0, false), (.a, .r, .a), false), ((.r, .b, .a), (1, false), (.a, .r, .a), false), ((.r, .b, .a), (2, false), (.a, .r, .a), false), ((.r, .b, .a), (3, false), (.a, .r, .a), false), ((.r, .b, .r), (0, true), (.a, .r, .a), false), ((.r, .b, .r), (0, true), (.a, .r, .a), true), ((.r, .b, .r), (1, true), (.a, .r, .a), false), ((.r, .b, .r), (1, true), (.a, .r, .a), true), ((.r, .b, .r), (2, true), (.a, .r, .a), false), ((.r, .b, .r), (2, true), (.a, .r, .a), true), ((.r, .b, .r), (3, true), (.a, .r, .a), false), ((.r, .b, .r), (3, true), (.a, .r, .a), true), ((.r, .r, .r), (0, true), (.r, .b, .r), true), ((.r, .r, .r), (1, true), (.r, .b, .r), true)]

def tB : List (Hi × Hi) := [((.a, .a, .b), (.a, .a, .b)), ((.a, .b, .a), (.a, .b, .a)), ((.a, .b, .r), (.a, .b, .r)), ((.a, .r, .a), (.a, .b, .a)), ((.a, .r, .a), (.a, .r, .a)), ((.b, .a, .a), (.b, .a, .a)), ((.b, .a, .b), (.b, .a, .b)), ((.b, .a, .r), (.b, .a, .r)), ((.b, .r, .a), (.a, .b, .a)), ((.b, .r, .a), (.b, .r, .a)), ((.b, .r, .b), (.b, .r, .b)), ((.r, .a, .a), (.b, .a, .a)), ((.r, .a, .a), (.r, .a, .a)), ((.r, .a, .b), (.b, .a, .b)), ((.r, .a, .b), (.r, .a, .b)), ((.r, .a, .r), (.b, .a, .r)), ((.r, .a, .r), (.r, .a, .r)), ((.r, .b, .a), (.r, .b, .a)), ((.r, .b, .r), (.r, .b, .r)), ((.r, .r, .r), (.a, .b, .r)), ((.r, .r, .r), (.b, .a, .b)), ((.r, .r, .r), (.b, .r, .b)), ((.r, .r, .r), (.b, .r, .r)), ((.r, .r, .r), (.r, .a, .b)), ((.r, .r, .r), (.r, .b, .r)), ((.r, .r, .r), (.r, .r, .r))]

def tE : List (Hi × LE) := [((.a, .a, .b), .b0), ((.a, .a, .b), .b4), ((.a, .b, .a), .a0), ((.a, .b, .a), .a4), ((.b, .a, .a), .a0), ((.b, .a, .a), .a1), ((.b, .a, .b), .b0), ((.b, .a, .b), .b4)]

def tV : List (Hi × Hi × Bool) := [((.a, .r, .a), (.a, .b, .a), false), ((.b, .r, .a), (.a, .b, .a), false), ((.b, .r, .r), (.b, .a, .b), true), ((.b, .r, .r), (.r, .a, .b), true), ((.r, .r, .r), (.b, .r, .b), true)]

/-- Every letter of `o` after the history `h` makes a word of `tW`. -/
def wo : Hi → List GL → Bool
  | _, [] => true
  | h, z :: o => decide ((h, z) ∈ tW) && wo (push h z) o

def ab (g : Gr) : Nat × Bool := (g.b, g.h)

/-- A group reads a letter: its new state (`none`: it vanishes) and the letters it sends. `true`: the first group. -/
def gstep : Nat × Bool → GL → Bool → Option (Option (Nat × Bool) × List GL)
  | (b, false), .r, true => some (some (b, true), [.a])
  | (b + 1, true), .r, true => some (some (b, true), [.b, .r])
  | (0, true), .r, true => some (none, [.b])
  | (b, false), .a, false => some (some (b, false), [.a])
  | (b, false), .b, false => some (some (b, false), [.b])
  | (b, false), .r, false => some (some (b, true), [.a])
  | (b, true), .b, false => some (some (b, false), [.r])
  | (b + 1, true), .a, false => some (some (b, false), [.b, .r])
  | (0, true), .a, false => some (none, [.b, .a])
  | _, _, _ => none

def letters : List GL := [.a, .b, .r]

def okIn (f : Bool) (hin : Hi) (z : GL) : Bool := if f then z == .r else decide ((hin, z) ∈ tW)

def stepOk (e : Hi × (Nat × Bool) × Hi × Bool) (z : GL) : Bool :=
  match gstep e.2.1 z e.2.2.2 with
  | some (some g, o) => wo e.2.2.1 o && decide ((push e.1 z, g, pushw e.2.2.1 o, e.2.2.2) ∈ tR)
  | some (none, o) => wo e.2.2.1 o && decide ((push e.1 z, pushw e.2.2.1 o, e.2.2.2) ∈ tV)
  | none => false

def chkR : Bool := tR.all fun e => letters.all fun z => !okIn e.2.2.2 e.1 z || stepOk e z

def chkB : Bool := tB.all fun e => letters.all fun z =>
  !decide ((e.1, z) ∈ tW) || (decide ((e.2, z) ∈ tW) && decide ((push e.1 z, push e.2 z) ∈ tB))

def chkC : Bool := tB.all fun e => tV.all fun v => tB.all fun e' =>
  !(e.2 == v.1 && v.2.1 == e'.1) || decide ((e.1, e'.2) ∈ tB)

def chkP : Bool := tV.all fun v => tB.all fun e => tR.all fun t =>
  !(v.2.2 && v.2.1 == e.1 && e.2 == t.1 && !t.2.2.2) || decide ((t.1, t.2.1, t.2.2.1, true) ∈ tR)

def endOk (h : Hi) (z : GL) (l : LE) : Bool :=
  match lend z l with
  | some (n, l') => decide ((push h z, l') ∈ tE) && decide ((push h z, push h z) ∈ tB) &&
      n.all fun g => !g.h && decide ((push h z, ab g, push h z, false) ∈ tR)
  | none => z == .r

def chkE : Bool := tE.all fun e => letters.all fun z => !decide ((e.1, z) ∈ tW) || endOk e.1 z e.2

theorem chkR_ok : chkR = true := by decide
theorem chkB_ok : chkB = true := by decide
theorem chkC_ok : chkC = true := by decide
theorem chkP_ok : chkP = true := by decide
theorem chkE_ok : chkE = true := by decide

theorem rspec {e : Hi × (Nat × Bool) × Hi × Bool} (he : e ∈ tR) {z : GL} (hz : okIn e.2.2.2 e.1 z = true) :
    stepOk e z = true := by
  have h := List.all_eq_true.1 chkR_ok e he
  have h2 := List.all_eq_true.1 h z (by cases z <;> simp [letters])
  simpa [hz] using h2

theorem bspec {p q : Hi} (h : (p, q) ∈ tB) {z : GL} (hw : (p, z) ∈ tW) :
    (q, z) ∈ tW ∧ (push p z, push q z) ∈ tB := by
  have h1 := List.all_eq_true.1 chkB_ok _ h
  have h2 := List.all_eq_true.1 h1 z (by cases z <;> simp [letters])
  simpa [hw] using h2

theorem cspec {p h1 h2 q : Hi} {f : Bool} (ha : (p, h1) ∈ tB) (hv : (h1, h2, f) ∈ tV) (hb : (h2, q) ∈ tB) :
    (p, q) ∈ tB := by
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 chkC_ok _ ha) _ hv) _ hb
  simpa using this

theorem pspec {h1 h2 h ho : Hi} {g : Nat × Bool} (hv : (h1, h2, true) ∈ tV) (hb : (h2, h) ∈ tB)
    (hr : (h, g, ho, false) ∈ tR) : (h, g, ho, true) ∈ tR := by
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 chkP_ok _ hv) _ hb) _ hr
  simpa using this

theorem espec {h : Hi} {l : LE} (he : (h, l) ∈ tE) {z : GL} (hw : (h, z) ∈ tW) : endOk h z l = true := by
  have h1 := List.all_eq_true.1 chkE_ok _ he
  have h2 := List.all_eq_true.1 h1 z (by cases z <;> simp [letters])
  simpa [hw] using h2

theorem wo1 {h : Hi} {x : GL} (hw : wo h [x] = true) : (h, x) ∈ tW := by simpa [wo] using hw
theorem wo2 {h : Hi} {x y : GL} (hw : wo h [x, y] = true) : (h, x) ∈ tW ∧ (push h x, y) ∈ tW := by
  simpa [wo] using hw

/-! ## The invariant -/

/-- `Chain h g l`: the groups `g` (none of them the first) and the left end `l` fit the tables, `h` being the
history of letters into the first of them (or into the left end). -/
inductive Chain : Hi → List Gr → LE → Prop
  | nil {h l} : (h, l) ∈ tE → Chain h [] l
  | cons {hin hout h' g r l} : (hin, ab g, hout, false) ∈ tR → (hout, h') ∈ tB → Chain h' r l → Chain hin (g :: r) l

/-- The letters that leave a boundary with history `p` reach the groups `g`. -/
def Into (p : Hi) (g : List Gr) (l : LE) : Prop := ∃ h, (p, h) ∈ tB ∧ Chain h g l

/-- The invariant of the states of the groups. -/
def Inv (s : GS) : Prop := ∃ g r hin hout, s.g = g :: r ∧ (hin, ab g, hout, true) ∈ tR ∧ Into hout r s.l

theorem chain_new {q : Hi} {l : LE} (hE : (q, l) ∈ tE) (hB : (q, q) ∈ tB) :
    ∀ {n : List Gr}, (∀ g ∈ n, (q, ab g, q, false) ∈ tR) → Chain q n l
  | [], _ => .nil hE
  | g :: n, h => .cons (h g (by simp)) hB (chain_new hE hB fun g' hg => h g' (by simp [hg]))

theorem send_inv {z : GL} {g : List Gr} {l : LE} {c : Nat} {g' : List Gr} {l' : LE} (hs : Send z g l c g' l') :
    ∀ {p : Hi}, Into p g l → (p, z) ∈ tW → Into (push p z) g' l' := by
  induction hs with
  | @lend z l n l' hl =>
    intro p ⟨h, hB, hC⟩ hW
    cases hC with
    | nil hE =>
      obtain ⟨hW', hB'⟩ := bspec hB hW
      have he := espec hE hW'
      simp only [endOk, hl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        Bool.and_eq_true] at he
      obtain ⟨⟨hE', hBB⟩, hn⟩ := he
      exact ⟨_, hB', chain_new hE' hBB fun g hg => (hn g hg).2⟩
  | @a b d r l c r' l' _ ih =>
    intro p ⟨h, hB, hC⟩ hW
    cases hC with
    | cons hR hB2 hC2 =>
      obtain ⟨hW', hB'⟩ := bspec hB hW
      have hs := rspec hR (z := .a) (by simpa [okIn] using hW')
      simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨h'', hB3, hC3⟩ := ih ⟨_, hB2, hC2⟩ (wo1 hs.1)
      exact ⟨_, hB', .cons hs.2 hB3 hC3⟩
  | @b b d r l c r' l' _ ih =>
    intro p ⟨h, hB, hC⟩ hW
    cases hC with
    | cons hR hB2 hC2 =>
      obtain ⟨hW', hB'⟩ := bspec hB hW
      have hs := rspec hR (z := .b) (by simpa [okIn] using hW')
      simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨h'', hB3, hC3⟩ := ih ⟨_, hB2, hC2⟩ (wo1 hs.1)
      exact ⟨_, hB', .cons hs.2 hB3 hC3⟩
  | @r b d r l c r' l' _ ih =>
    intro p ⟨h, hB, hC⟩ hW
    cases hC with
    | cons hR hB2 hC2 =>
      obtain ⟨hW', hB'⟩ := bspec hB hW
      have hs := rspec hR (z := .r) (by simpa [okIn] using hW')
      simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨h'', hB3, hC3⟩ := ih ⟨_, hB2, hC2⟩ (wo1 hs.1)
      exact ⟨_, hB', .cons hs.2 hB3 hC3⟩
  | @hb b d r l c r' l' _ ih =>
    intro p ⟨h, hB, hC⟩ hW
    cases hC with
    | cons hR hB2 hC2 =>
      obtain ⟨hW', hB'⟩ := bspec hB hW
      have hs := rspec hR (z := .b) (by simpa [okIn] using hW')
      simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨h'', hB3, hC3⟩ := ih ⟨_, hB2, hC2⟩ (wo1 hs.1)
      exact ⟨_, hB', .cons hs.2 hB3 hC3⟩
  | @ha b d r l c c' r₁ l₁ r' l' _ _ ih1 ih2 =>
    intro p ⟨h, hB, hC⟩ hW
    cases hC with
    | cons hR hB2 hC2 =>
      obtain ⟨hW', hB'⟩ := bspec hB hW
      have hs := rspec hR (z := .a) (by simpa [okIn] using hW')
      simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hw := wo2 hs.1
      obtain ⟨h'', hB3, hC3⟩ := ih2 (ih1 ⟨_, hB2, hC2⟩ hw.1) hw.2
      exact ⟨_, hB', .cons hs.2 hB3 hC3⟩
  | @v d r l c c' r₁ l₁ r' l' _ _ _ ih1 ih2 =>
    intro p ⟨h, hB, hC⟩ hW
    cases hC with
    | cons hR hB2 hC2 =>
      obtain ⟨hW', hB'⟩ := bspec hB hW
      have hs := rspec hR (z := .a) (by simpa [okIn] using hW')
      simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hw := wo2 hs.1
      obtain ⟨q, hBq, hCq⟩ := ih2 (ih1 ⟨_, hB2, hC2⟩ hw.1) hw.2
      exact ⟨q, cspec hB' hs.2 hBq, hCq⟩

theorem inv_start : Inv groupStart :=
  ⟨_, _, (.a, .b, .r), (.a, .b, .a), rfl, by decide, (.a, .b, .a), by decide,
    .cons (hout := (.r, .b, .a)) (h' := (.r, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .r, .a)) (h' := (.a, .r, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .r)) (h' := (.a, .b, .r)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.nil (by decide))))))))⟩

theorem first_inv {s s' : GS} (hf : First s s') : Inv s → Inv s' := by
  induction hf with
  | @keep x b d r l c g' l' hs =>
    intro ⟨g, r0, hin, hout, hg, hR, hI⟩
    simp only [List.cons.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    cases hs with
    | r hs' =>
      have hst := rspec hR (z := .r) (by simp [okIn])
      simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hst
      exact ⟨_, _, _, _, rfl, hst.2, send_inv hs' hI (wo1 hst.1)⟩
  | @hit x b d r l c c' r₁ l₁ r' l' hs1 hs2 =>
    intro ⟨g, r0, hin, hout, hg, hR, hI⟩
    simp only [List.cons.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    have hst := rspec hR (z := .r) (by simp [okIn])
    simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hst
    have hw := wo2 hst.1
    exact ⟨_, _, _, _, rfl, hst.2, send_inv hs2 (send_inv hs1 hI hw.1) hw.2⟩
  | @gone x d r l c r₁ l₁ s' _ hs hf ih =>
    intro ⟨g, r0, hin, hout, hg, hR, hI⟩
    simp only [List.cons.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    have hst := rspec hR (z := .r) (by simp [okIn])
    simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hst
    obtain ⟨q, hBq, hCq⟩ := send_inv hs hI (wo1 hst.1)
    cases hCq with
    | nil _ => cases hf
    | cons hR1 hB1 hC1 => exact ih ⟨_, _, _, _, rfl, pspec hst.2 hBq hR1, ⟨_, hB1, hC1⟩⟩

theorem rounds_inv {s : GS} (h : Rounds groupStart s) : Inv s := by
  induction h with
  | refl => exact inv_start
  | step _ hr ih => exact first_inv hr.2 ih


/-! ## A round as a function

`pfirst` computes a round, letter by letter as `Send` does, and says why it fails: `rleft` when an r would get past
the last group of the round's start, when that last group would vanish, or when the first group is the last one;
`other` for everything else.
Groups that the left end writes during the round are kept apart in `N`; only `a` and `b` reach them. -/

inductive Ev where
  | rleft | other
  deriving DecidableEq, Repr

abbrev Res := Except Ev (Nat × List Gr × List Gr × LE)

/-- A letter that has passed all groups of the round's start: it goes through the new ones `N` to the left end. -/
def end1 (z : GL) (N : List Gr) (l : LE) : Res :=
  match z with
  | .r => .error .rleft
  | z => match lend z l with
    | some (n, l') => .ok (0, [], N ++ n, l')
    | none => .error .other

/-- Letters that have passed all groups of the round's start. -/
def endW : List GL → List Gr → LE → Res
  | [], N, l => .ok (0, [], N, l)
  | z :: w, N, l =>
    match end1 z N l with
    | .ok (_, _, N1, l1) => endW w N1 l1
    | .error e => .error e

mutual
/-- The letter `z` enters the groups `old` (then `N`, then the left end). -/
def pw1 : Nat → List Gr → GL → List Gr → LE → Res
  | _, [], z, N, l => end1 z N l
  | _, [g], z, N, l =>
    match gstep (ab g) z false with
    | some (some (b, h), oz) =>
      match endW oz N l with
      | .ok (_, _, N', l') => .ok (0, [⟨b, g.d, h⟩], N', l')
      | .error e => .error e
    | some (none, _) => .error .rleft
    | none => .error .other
  | 0, _ :: _ :: _, _, _, _ => .error .other
  | n + 1, g :: g2 :: r, z, N, l =>
    match gstep (ab g) z false with
    | some (some (b, h), oz) =>
      match pwN n (g2 :: r) oz N l with
      | .ok (c, r', N', l') => .ok (0, ⟨b, g.d + c, h⟩ :: r', N', l')
      | .error e => .error e
    | some (none, oz) =>
      match pwN n (g2 :: r) oz N l with
      | .ok (c, r', N', l') => .ok (g.d + c, r', N', l')
      | .error e => .error e
    | none => .error .other
  termination_by n => (n, 0)
/-- The letters `w` enter the groups one after the other. -/
def pwN : Nat → List Gr → List GL → List Gr → LE → Res
  | _, old, [], N, l => .ok (0, old, N, l)
  | n, old, z :: w, N, l =>
    match pw1 n old z N l with
    | .ok (c1, r1, N1, l1) =>
      match pwN n r1 w N1 l1 with
      | .ok (c2, r2, N2, l2) => .ok (c1 + c2, r2, N2, l2)
      | .error e => .error e
    | .error e => .error e
  termination_by n _ w => (n, w.length + 1)
end

/-- A round: the first group reads the r of the long unit. -/
def pfirst : Nat → Nat → List Gr → List Gr → LE → Except Ev GS
  | _, _, [], _, _ => .error .rleft
  | _, _, [_], _, _ => .error .rleft
  | 0, _, _ :: _ :: _, _, _ => .error .other
  | _k + 1, x, ⟨b, d, false⟩ :: g2 :: r, N, l =>
    match pwN (r.length + 1) (g2 :: r) [.a] N l with
    | .ok (c, r', N', l') => .ok ⟨x - 1, ⟨b, d + c, true⟩ :: (r' ++ N'), l'⟩
    | .error e => .error e
  | _k + 1, x, ⟨b + 1, d, true⟩ :: g2 :: r, N, l =>
    match pwN (r.length + 1) (g2 :: r) [.b, .r] N l with
    | .ok (_, r', N', l') => .ok ⟨x - 1, ⟨b, d, true⟩ :: (r' ++ N'), l'⟩
    | .error e => .error e
  | k + 1, x, ⟨0, d, true⟩ :: g2 :: r, N, l =>
    match pwN (r.length + 1) (g2 :: r) [.b] N l with
    | .ok (_, r', N', l') => pfirst k (x + 3 * d) r' N' l'
    | .error e => .error e

/-- The next round of a state, or why there is none. -/
def pround (s : GS) : Except Ev GS := pfirst s.g.length s.x s.g [] s.l


/-! ## The function gives rounds -/

/-- Letters sent one after the other. -/
inductive SendW : List GL → List Gr → LE → Nat → List Gr → LE → Prop
  | nil {g l} : SendW [] g l 0 g l
  | cons {z w g l c g1 l1 c' g' l'} : Send z g l c g1 l1 → SendW w g1 l1 c' g' l' → SendW (z :: w) g l (c + c') g' l'

def Plain (N : List Gr) : Prop := ∀ g ∈ N, g.h = false

theorem sendb_zero {g : List Gr} {l : LE} {c : Nat} {g' : List Gr} {l' : LE} (h : Send .b g l c g' l') : c = 0 := by
  cases h <;> rfl

theorem sendr_zero {g : List Gr} {l : LE} {c : Nat} {g' : List Gr} {l' : LE} (h : Send .r g l c g' l') : c = 0 := by
  cases h with
  | lend hl => rfl
  | r _ => rfl

theorem sw1 {x : GL} {T : List Gr} {l : LE} {c : Nat} {T' : List Gr} {l' : LE} (h : SendW [x] T l c T' l') :
    Send x T l c T' l' := by
  cases h with
  | cons hs hn => cases hn; simpa using hs

theorem sw2 {x y : GL} {T : List Gr} {l : LE} {c : Nat} {T' : List Gr} {l' : LE} (h : SendW [x, y] T l c T' l') :
    ∃ c1 T1 l1 c2, Send x T l c1 T1 l1 ∧ Send y T1 l1 c2 T' l' ∧ c = c1 + c2 := by
  cases h with
  | cons hs hn => cases hn with
    | cons hs2 hn2 => cases hn2; exact ⟨_, _, _, _, hs, hs2, by simp⟩

theorem lend_plain {z : GL} {l l' : LE} {n : List Gr} (h : lend z l = some (n, l')) : Plain n := by
  cases z <;> cases l <;> simp only [lend, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [Plain]

theorem plain_app {N n : List Gr} (h1 : Plain N) (h2 : Plain n) : Plain (N ++ n) := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact h1 g h
  · exact h2 g h

theorem end1_ok {z : GL} {N : List Gr} {l : LE} {c : Nat} {r N' : List Gr} {l' : LE}
    (h : end1 z N l = .ok (c, r, N', l')) (hN : Plain N) : Send z N l c N' l' ∧ r = [] ∧ Plain N' ∧ c = 0 := by
  unfold end1 at h
  split at h
  · cases h
  · rename_i z' _
    split at h
    · rename_i n l2 hl
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨send_plain hl hN, rfl, plain_app hN (lend_plain hl), rfl⟩
    · cases h

theorem endW_ok : ∀ {w : List GL} {N : List Gr} {l : LE} {c : Nat} {r N' : List Gr} {l' : LE},
    endW w N l = .ok (c, r, N', l') → Plain N → SendW w N l c N' l' ∧ r = [] ∧ Plain N' ∧ c = 0
  | [], N, l, c, r, N', l', h, hN => by
    simp only [endW, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨.nil, rfl, hN, rfl⟩
  | z :: w, N, l, c, r, N', l', h, hN => by
    simp only [endW] at h
    split at h
    · rename_i c1 r1 N1 l1 h1
      obtain ⟨hs, -, hN1, c0⟩ := end1_ok h1 hN
      obtain ⟨hw, hr, hN', hc⟩ := endW_ok h hN1
      exact ⟨by simpa [c0, hc] using SendW.cons hs hw, hr, hN', hc⟩
    · cases h

/-- What one letter does to a group, as a step of `Send`. -/
theorem step_send {g : Gr} {z : GL} {b : Nat} {h : Bool} {oz : List GL} {T : List Gr} {l : LE} {c : Nat}
    {T' : List Gr} {l' : LE} (hg : gstep (ab g) z false = some (some (b, h), oz)) (hw : SendW oz T l c T' l') :
    Send z (g :: T) l 0 (⟨b, g.d + c, h⟩ :: T') l' := by
  obtain ⟨b0, d0, h0⟩ := g
  cases h0 <;> cases z <;> (try cases b0) <;> simp [gstep, ab] at hg <;> obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hg <;>
  first
    | exact .a (sw1 hw)
    | exact .r (sw1 hw)
    | (have hs := sw1 hw; rw [sendb_zero hs]; exact .b hs)
    | (have hs := sw1 hw; rw [sendr_zero hs]; exact .hb hs)
    | (obtain ⟨c1, T1, l1, c2, h1, h2, rfl⟩ := sw2 hw
       rw [sendb_zero h1, sendr_zero h2]; exact .ha h1 h2)

theorem step_gone {g : Gr} {z : GL} {oz : List GL} {T : List Gr} {l : LE} {c : Nat} {T' : List Gr} {l' : LE}
    (hg : gstep (ab g) z false = some (none, oz)) (hw : SendW oz T l c T' l') (hT : T ≠ []) :
    Send z (g :: T) l (g.d + c) T' l' := by
  obtain ⟨b0, d0, h0⟩ := g
  cases h0 <;> cases z <;> (try cases b0) <;> simp [gstep, ab] at hg
  subst hg
  obtain ⟨c1, T1, l1, c2, h1, h2, rfl⟩ := sw2 hw
  rw [sendb_zero h1, Nat.zero_add]; exact .v hT h1 h2


def P1 (n : Nat) : Prop := ∀ {old : List Gr} {z : GL} {N : List Gr} {l : LE} {c : Nat} {r1 N1 : List Gr} {l1 : LE},
  pw1 n old z N l = .ok (c, r1, N1, l1) → Plain N →
  Send z (old ++ N) l c (r1 ++ N1) l1 ∧ Plain N1 ∧ (old ≠ [] → r1 ≠ []) ∧ r1.length ≤ old.length

def PN (n : Nat) : Prop := ∀ {w : List GL} {old N : List Gr} {l : LE} {c : Nat} {r1 N1 : List Gr} {l1 : LE},
  pwN n old w N l = .ok (c, r1, N1, l1) → Plain N →
  SendW w (old ++ N) l c (r1 ++ N1) l1 ∧ Plain N1 ∧ (old ≠ [] → r1 ≠ []) ∧ r1.length ≤ old.length

theorem pwN_of {n : Nat} (H : P1 n) : PN n := by
  intro w
  induction w with
  | nil =>
    intro old N l c r1 N1 l1 h hN
    rw [pwN] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨.nil, hN, id, Nat.le_refl _⟩
  | cons z w ih =>
    intro old N l c r1 N1 l1 h hN
    rw [pwN] at h
    split at h
    · rename_i c1 q1 M1 k1 h1
      split at h
      · rename_i c2 q2 M2 k2 h2
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hs, hM1, hn1, hl1⟩ := H h1 hN
        obtain ⟨hw, hM2, hn2, hl2⟩ := ih h2 hM1
        exact ⟨.cons hs hw, hM2, fun h => hn2 (hn1 h), Nat.le_trans hl2 hl1⟩
      · cases h
    · cases h

theorem pw1_last {n : Nat} {g : Gr} {z : GL} {N : List Gr} {l : LE} {c : Nat} {r1 N1 : List Gr} {l1 : LE}
    (h : pw1 n [g] z N l = .ok (c, r1, N1, l1)) (hN : Plain N) :
    Send z ([g] ++ N) l c (r1 ++ N1) l1 ∧ Plain N1 ∧ ([g] ≠ [] → r1 ≠ []) ∧ r1.length ≤ [g].length := by
  rw [pw1] at h
  split at h
  · rename_i b hh oz hg
    split at h
    · rename_i c' q N' l' he
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hw, -, hN', hc⟩ := endW_ok he hN
      subst hc
      exact ⟨step_send hg hw, hN', by simp, by simp⟩
    · cases h
  · cases h
  · cases h

theorem pw1_nil {n : Nat} {z : GL} {N : List Gr} {l : LE} {c : Nat} {r1 N1 : List Gr} {l1 : LE}
    (h : pw1 n [] z N l = .ok (c, r1, N1, l1)) (hN : Plain N) :
    Send z ([] ++ N) l c (r1 ++ N1) l1 ∧ Plain N1 ∧ (([] : List Gr) ≠ [] → r1 ≠ []) ∧ r1.length ≤ ([] : List Gr).length := by
  rw [pw1] at h
  obtain ⟨hs, rfl, hN1, -⟩ := end1_ok h hN
  exact ⟨by simpa using hs, hN1, by simp, by simp⟩

theorem pw_ok : ∀ n, P1 n ∧ PN n := by
  intro n
  induction n with
  | zero =>
    have H : P1 0 := by
      intro old z N l c r1 N1 l1 h hN
      match old, h with
      | [], h => exact pw1_nil h hN
      | [g], h => exact pw1_last h hN
      | _ :: _ :: _, h => rw [pw1] at h; cases h
    exact ⟨H, pwN_of H⟩
  | succ n ih =>
    have H : P1 (n + 1) := by
      intro old z N l c r1 N1 l1 h hN
      match old, h with
      | [], h => exact pw1_nil h hN
      | [g], h => exact pw1_last h hN
      | g :: g2 :: r, h =>
        rw [pw1] at h
        split at h
        · rename_i b hh oz hg
          split at h
          · rename_i c' q N' l' he
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            obtain ⟨hw, hN', -, hl⟩ := ih.2 he hN
            exact ⟨step_send hg hw, hN', by simp, by simp at hl ⊢; omega⟩
          · cases h
        · rename_i oz hg
          split at h
          · rename_i c' q N' l' he
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            obtain ⟨hw, hN', hn, hl⟩ := ih.2 he hN
            exact ⟨step_gone hg hw (by simp), hN', fun _ => hn (by simp), by simp at hl ⊢; omega⟩
          · cases h
        · cases h
    exact ⟨H, pwN_of H⟩

theorem pfirst_ok : ∀ {k x : Nat} {old N : List Gr} {l : LE} {s' : GS}, pfirst k x old N l = .ok s' → Plain N →
    First ⟨x, old ++ N, l⟩ s' := by
  intro k
  induction k with
  | zero =>
    intro x old N l s' h hN
    match old, h with
    | [], h => simp [pfirst] at h
    | [_], h => simp [pfirst] at h
    | _ :: _ :: _, h => simp [pfirst] at h
  | succ k ih =>
    intro x old N l s' h hN
    match old, h with
    | [], h => simp [pfirst] at h
    | [_], h => simp [pfirst] at h
    | ⟨b, d, false⟩ :: g2 :: r, h =>
      simp only [pfirst] at h
      split at h
      · rename_i c r' N' l' he
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨hw, -⟩ := (pw_ok _).2 he hN
        exact .keep (.r (sw1 hw))
      · cases h
    | ⟨b + 1, d, true⟩ :: g2 :: r, h =>
      simp only [pfirst] at h
      split at h
      · rename_i c r' N' l' he
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨hw, -⟩ := (pw_ok _).2 he hN
        obtain ⟨c1, T1, l1, c2, h1, h2, -⟩ := sw2 hw
        exact .hit h1 h2
      · cases h
    | ⟨0, d, true⟩ :: g2 :: r, h =>
      simp only [pfirst] at h
      split at h
      · rename_i c r' N' l' he
        obtain ⟨hw, hN', -⟩ := (pw_ok _).2 he hN
        exact .gone (by simp) (sw1 hw) (ih h hN')
      · cases h


/-! ## The function fails only when an r gets past the last group -/

theorem walkE : ∀ {N : List Gr} {p : Hi} {l : LE} {z : GL}, Plain N → Into p N l → (p, z) ∈ tW → z ≠ .r →
    ∃ he, (he, l) ∈ tE ∧ (he, z) ∈ tW
  | [], p, l, z, _, ⟨h, hB, hC⟩, hW, _ => by
    cases hC with
    | nil hE => exact ⟨h, hE, (bspec hB hW).1⟩
  | g :: N, p, l, z, hN, ⟨h, hB, hC⟩, hW, hz => by
    cases hC with
    | cons hR hB2 hC2 =>
      have hW' := (bspec hB hW).1
      have hs := rspec hR (z := z) (by simpa [okIn] using hW')
      have hg : g.h = false := hN g (by simp)
      obtain ⟨b, d, gh⟩ := g
      simp only at hg
      subst hg
      cases z with
      | r => exact absurd rfl hz
      | a =>
        simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
        exact walkE (fun g' hg' => hN g' (by simp [hg'])) ⟨_, hB2, hC2⟩ (wo1 hs.1) hz
      | b =>
        simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
        exact walkE (fun g' hg' => hN g' (by simp [hg'])) ⟨_, hB2, hC2⟩ (wo1 hs.1) hz

theorem end1_prog {z : GL} {N : List Gr} {l : LE} {p : Hi} (hN : Plain N) (hI : Into p N l) (hW : (p, z) ∈ tW) :
    end1 z N l ≠ .error .other := by
  cases z with
  | r => simp [end1]
  | a =>
    obtain ⟨he, hE, hW'⟩ := walkE hN hI hW (by simp)
    have := espec hE hW'
    unfold endOk at this
    unfold end1
    split at this
    · rename_i n l' hl; simp [hl]
    · simp at this
  | b =>
    obtain ⟨he, hE, hW'⟩ := walkE hN hI hW (by simp)
    have := espec hE hW'
    unfold endOk at this
    unfold end1
    split at this
    · rename_i n l' hl; simp [hl]
    · simp at this

theorem endW_prog : ∀ {w : List GL} {N : List Gr} {l : LE} {p : Hi}, Plain N → Into p N l → wo p w = true →
    endW w N l ≠ .error .other
  | [], N, l, p, _, _, _ => by simp [endW]
  | z :: w, N, l, p, hN, hI, hw => by
    simp only [wo, Bool.and_eq_true, decide_eq_true_eq] at hw
    have h1 := end1_prog hN hI hw.1
    simp only [endW]
    split
    · rename_i c1 r1 N1 l1 he
      obtain ⟨hs, -, hN1, -⟩ := end1_ok he hN
      exact endW_prog hN1 (send_inv hs hI hw.1) hw.2
    · rename_i e he
      intro h; cases h; exact h1 he

def Q1 (n : Nat) : Prop := ∀ {old : List Gr} {z : GL} {N : List Gr} {l : LE} {p : Hi},
  old.length ≤ n + 1 → Into p (old ++ N) l → (p, z) ∈ tW → Plain N → pw1 n old z N l ≠ .error .other

def QN (n : Nat) : Prop := ∀ {w : List GL} {old N : List Gr} {l : LE} {p : Hi},
  old.length ≤ n + 1 → Into p (old ++ N) l → wo p w = true → Plain N → pwN n old w N l ≠ .error .other

theorem qN_of {n : Nat} (H : Q1 n) : QN n := by
  intro w
  induction w with
  | nil => intro old N l p _ _ _ _; simp [pwN]
  | cons z w ih =>
    intro old N l p hlen hI hw hN
    simp only [wo, Bool.and_eq_true, decide_eq_true_eq] at hw
    rw [pwN]
    split
    · rename_i c1 r1 N1 l1 h1
      obtain ⟨hs, hN1, -, hl⟩ := (pw_ok n).1 h1 hN
      have h2 := ih (Nat.le_trans hl hlen) (send_inv hs hI hw.1) hw.2 hN1
      split
      · simp
      · rename_i e he; intro h; cases h; exact h2 he
    · rename_i e he; intro h; cases h; exact H hlen hI hw.1 hN he

theorem q1_last {n : Nat} {g : Gr} {z : GL} {N : List Gr} {l : LE} {p : Hi} (hI : Into p ([g] ++ N) l)
    (hW : (p, z) ∈ tW) (hN : Plain N) : pw1 n [g] z N l ≠ .error .other := by
  obtain ⟨h, hB, hC⟩ := hI
  cases hC with
  | cons hR hB2 hC2 =>
    have hs := rspec hR (z := z) (by simpa [okIn] using (bspec hB hW).1)
    rw [pw1]
    unfold stepOk at hs
    split
    · rename_i b hh oz hg
      rw [hg] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have := endW_prog hN ⟨_, hB2, hC2⟩ hs.1
      split
      · simp
      · rename_i e he; intro h; cases h; exact this he
    · simp
    · rename_i hg; rw [hg] at hs; simp at hs

theorem q_ok : ∀ n, Q1 n ∧ QN n := by
  intro n
  induction n with
  | zero =>
    have H : Q1 0 := by
      intro old z N l p hlen hI hW hN
      match old, hlen, hI with
      | [], _, hI => rw [pw1]; exact end1_prog hN (by simpa using hI) hW
      | [g], _, hI => exact q1_last hI hW hN
      | _ :: _ :: _, hlen, _ => simp at hlen
    exact ⟨H, qN_of H⟩
  | succ n ih =>
    have H : Q1 (n + 1) := by
      intro old z N l p hlen hI hW hN
      match old, hlen, hI with
      | [], _, hI => rw [pw1]; exact end1_prog hN (by simpa using hI) hW
      | [g], _, hI => exact q1_last hI hW hN
      | g :: g2 :: r, hlen, hI =>
        obtain ⟨h, hB, hC⟩ := hI
        cases hC with
        | cons hR hB2 hC2 =>
          have hs := rspec hR (z := z) (by simpa [okIn] using (bspec hB hW).1)
          have hlen' : (g2 :: r).length ≤ n + 1 := by simp at hlen ⊢; omega
          rw [pw1]
          unfold stepOk at hs
          split
          · rename_i b hh oz hg
            rw [hg] at hs
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
            have := ih.2 hlen' ⟨_, hB2, hC2⟩ hs.1 hN
            split
            · simp
            · rename_i e he; intro h; cases h; exact this he
          · rename_i oz hg
            rw [hg] at hs
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
            have := ih.2 hlen' ⟨_, hB2, hC2⟩ hs.1 hN
            split
            · simp
            · rename_i e he; intro h; cases h; exact this he
          · rename_i hg; rw [hg] at hs; simp at hs
    exact ⟨H, qN_of H⟩

theorem pfirst_prog : ∀ {k x : Nat} {old N : List Gr} {l : LE}, old.length ≤ k → Plain N →
    Inv ⟨x, old ++ N, l⟩ → pfirst k x old N l ≠ .error .other := by
  intro k
  induction k with
  | zero =>
    intro x old N l hlen _ _
    match old, hlen with
    | [], _ => simp [pfirst]
  | succ k ih =>
    intro x old N l hlen hN hI
    match old, hlen, hI with
    | [], _, _ => simp [pfirst]
    | [_], _, _ => simp [pfirst]
    | g :: g2 :: r, hlen, ⟨g', r0, hin, hout, hg, hR, hInto⟩ =>
      simp only [List.cons_append, List.cons.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have hlen' : (g2 :: r).length ≤ r.length + 1 + 1 := by simp
      obtain ⟨b, d, gh⟩ := g
      have hs := rspec hR (z := .r) (by simp [okIn])
      cases gh with
      | false =>
        simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
        have := (q_ok _).2 hlen' hInto hs.1 hN
        simp only [pfirst]
        split
        · simp
        · rename_i e he; intro h; cases h; exact this he
      | true =>
        cases b with
        | succ b =>
          simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
          have := (q_ok _).2 hlen' hInto hs.1 hN
          simp only [pfirst]
          split
          · simp
          · rename_i e he; intro h; cases h; exact this he
        | zero =>
          simp only [stepOk, gstep, ab, Bool.and_eq_true, decide_eq_true_eq] at hs
          have := (q_ok _).2 hlen' hInto hs.1 hN
          simp only [pfirst]
          split
          · rename_i c r' N' l' he
            obtain ⟨hw, hN', -, hl⟩ := (pw_ok _).2 he hN
            have hlk : r'.length ≤ k := by simp at hl hlen; omega
            match r', hw, hlk with
            | [], _, _ => simp [pfirst]
            | [_], _, _ => simp [pfirst]
            | g1 :: g3 :: r'', hw, hlk =>
              obtain ⟨q, hBq, hCq⟩ := send_inv (sw1 hw) hInto (wo1 hs.1)
              cases hCq with
              | cons hR1 hB1 hC1 => exact ih hlk hN' ⟨_, _, _, _, rfl, pspec hs.2 hBq hR1, ⟨_, hB1, hC1⟩⟩
          · rename_i e he; intro h; cases h; exact this he


/-! ## A later start

`groupStart` has only eight groups, and two rounds later an r gets past all of them. 100 rounds later (by the proved
fast rounds of `GroupBound.lean`) there are 127 groups, and no r gets that far again in the runs. -/

def frs : Nat → Nat → List Gr → Back → Option (Nat × List Gr × Back)
  | 0, x, f, q => some (x, f, q)
  | k + 1, x, f, q => if x = 0 then none else match ffirst 1000 x f q with
    | some (x, f, q) => frs k x f q
    | none => none

theorem Rounds.head {s t u : GS} (h : Round s t) (r : Rounds t u) : Rounds s u := by
  induction r with
  | refl => exact .step .refl h
  | step _ h2 ih => exact .step ih h2

theorem frs_ok : ∀ {k x x' : Nat} {f f' : List Gr} {q q' : Back}, frs k x f q = some (x', f', q') → q.Ok →
    Rounds ⟨x, f ++ q.all, q.l⟩ ⟨x', f' ++ q'.all, q'.l⟩ := by
  intro k
  induction k with
  | zero => intro x x' f f' q q' h _; simp only [frs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .refl
  | succ k ih =>
    intro x x' f f' q q' h hq
    simp only [frs] at h
    split at h
    · cases h
    · rename_i hx
      split at h
      · rename_i x1 f1 q1 h1
        obtain ⟨hF, hq1⟩ := ffirst_ok h1 hq
        exact Rounds.head ⟨hx, hF⟩ (ih h hq1)
      · cases h

def startK : GS := ⟨29, [⟨3, 2, true⟩, ⟨3, 1, false⟩, ⟨1, 1, false⟩, ⟨2, 0, false⟩, ⟨2, 1, false⟩, ⟨3, 0, false⟩, ⟨2, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨0, 1, false⟩, ⟨3, 1, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩, ⟨3, 0, false⟩], .a0⟩

theorem startK_eq : (frs 100 groupStart.x groupStart.g ⟨[], [], 0, groupStart.l⟩).map
    (fun r => (⟨r.1, r.2.1 ++ r.2.2.all, r.2.2.l⟩ : GS)) = some startK := by decide +kernel

theorem rounds_startK : Rounds groupStart startK := by
  have h := startK_eq
  cases hf : frs 100 groupStart.x groupStart.g ⟨[], [], 0, groupStart.l⟩ with
  | none => rw [hf] at h; cases h
  | some r =>
    obtain ⟨x', f', q'⟩ := r
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have := frs_ok hf ⟨by simp [Back.all], by simp [Back.all]⟩
    rw [← h]
    simpa [Back.all] using this

theorem inv_startK : Inv startK :=
  ⟨_, _, (.a, .b, .r), (.a, .b, .a), rfl, by decide, (.a, .b, .a), by decide,
    (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.cons (hout := (.a, .b, .a)) (h' := (.a, .b, .a)) (by decide) (by decide)
      (.nil (by decide))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩


/-! ## A halt needs the long unit to be used up, or an r to get past the last group -/

theorem rounds_inv' {s0 s : GS} (h : Rounds s0 s) (h0 : Inv s0) : Inv s := by
  induction h with
  | refl => exact h0
  | step _ hr ih => exact first_inv hr.2 ih

theorem rounds_reach {s t : GS} (h : Rounds s t) : Reach s.enc t.enc := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hr ih =>
    obtain ⟨t', ht, hr'⟩ := round_ok hr
    exact ih.trans (Reach.head ht hr')

theorem reach_startK : Reach chainStart startK.enc :=
  (show Reach chainStart groupStart.enc from ⟨40, groupStart_ok⟩).trans (rounds_reach rounds_startK)

/-- As `halt_needs_stuck_groups`, from any state that the chain reaches. -/
theorem halt_needs_stuck_from {s0 : GS} (h0 : Reach chainStart s0.enc) (h : HaltsFromBlank) :
    ∃ s, Rounds s0 s ∧ ¬ ∃ s', Round s s' := by
  obtain ⟨m, hm⟩ := h0
  refine Classical.byContradiction fun hn => ?_
  have go : ∀ s, Rounds s0 s → ∃ s', Round s s' := fun s hs =>
    Classical.byContradiction fun h' => hn ⟨s, hs, h'⟩
  have all : ∀ n, ∃ k s, n ≤ k ∧ Rounds s0 s ∧ citer k chainStart = some s.enc := by
    intro n
    induction n with
    | zero => exact ⟨m, _, by omega, .refl, hm⟩
    | succ n ih =>
      obtain ⟨k, s, hk, hs, hc⟩ := ih
      obtain ⟨s', h'⟩ := go s hs
      obtain ⟨t, ht, j, hj⟩ := round_ok h'
      exact ⟨k + (j + 1), s', by omega, hs.step h', by rw [citer_add, hc]; simp [citer, ht, hj]⟩
  obtain ⟨n, hn'⟩ := halt_needs_chain_case h
  obtain ⟨k, s, hk, -, hc⟩ := all n
  rw [show k = n + (k - n) by omega, citer_add, hn'] at hc
  cases hc

/-- **A halt needs the long unit to be used up, or an r to get past the last group.** If the machine halts from
blank tape, then after some number of rounds from `startK` (100 rounds after `groupStart`) either the long unit is
used up, or in the next round an r gets past the last group of the round's start, or that last group vanishes, or
the first group is the last one (`pround` fails with `rleft`). The letters that the group table leaves out never
come. -/
theorem halt_needs_rleft (h : HaltsFromBlank) :
    ∃ s, Rounds startK s ∧ (s.x = 0 ∨ pround s = .error .rleft) := by
  obtain ⟨s, hs, hn⟩ := halt_needs_stuck_from reach_startK h
  refine ⟨s, hs, ?_⟩
  by_cases hx : s.x = 0
  · exact .inl hx
  · right
    have hI := rounds_inv' hs inv_startK
    have hI' : Inv ⟨s.x, s.g ++ [], s.l⟩ := by simpa using hI
    cases hp : pround s with
    | ok s' =>
      exfalso
      apply hn
      have hF := pfirst_ok hp (by simp [Plain])
      exact ⟨s', hx, by simpa using hF⟩
    | error e =>
      cases e with
      | rleft => rfl
      | other => exact absurd hp (pfirst_prog (by simp) (by simp [Plain]) hI')

end H72026.Sweep

#print axioms H72026.Sweep.halt_needs_rleft
