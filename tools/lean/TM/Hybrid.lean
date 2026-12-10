import TM.Basic
import TM.Fin

/-!
# A partial map made total, with re-entry

Many holdouts are reduced to a map `F` on macro configurations ("nodes") that is proved where it is defined but
answers `stuck` on cases no rule covers.  A halts-iff for the orbit of `F` then needs the hypothesis that the orbit
never gets stuck, and for a Collatz-like machine that hypothesis is as hard as the halting question itself.

This file removes it in a uniform way.  The *hybrid* run follows `F` while it is defined; at a stuck node it writes
the configuration out as two lists and runs the machine one step at a time, and after every step it tries to read
the configuration as a node again (`parse`).  When that succeeds it is back on `F`.  So the hybrid run is `F` with a
cell-level patch for the uncovered cases, and it returns to the model after each patch whenever the machine does.

* `Model`, `Model.Sound`: what a machine folder supplies: `F` with its soundness, the written-out configuration of a
  node (`toF`) and a reader (`parse`), each with a one-line correctness proof.
* `halts_iff`: the machine halts from a node's configuration iff the hybrid run from that node reaches `halt`.  No
  hypothesis.
* `hrun_orbit`, `hrun_orbit_halt`: while the orbit of `F` is not stuck, the hybrid run is that orbit.

`parse` may be as weak as it likes (`fun _ => none` gives the plain fallback with no re-entry); only its
soundness (`cfg n = c.toCfg`) is used.  `verified` builds a sound reader from any decoder: it accepts a decoded node
only if the node's written-out configuration equals the given one up to trailing blank cells (`verified_sound`).
-/

namespace TM
namespace Hybrid

variable {Q N : Type}

/-- The result of one move of a partial map on nodes. -/
inductive Res (N : Type) where
  | next (n : N)
  | halt
  | stuck

/-- A partial map on nodes, with the two ways to go between nodes and written-out configurations. -/
structure Model (Q N : Type) where
  cfg : N → Cfg Q
  F : N → Res N
  toF : N → FCfg Q
  parse : FCfg Q → Option N

/-- What makes a model correct for the machine `δ`. -/
structure Model.Sound (δ : Q → Bool → Option (Bool × Dir × Q)) (M : Model Q N) : Prop where
  next : ∀ n n', M.F n = .next n' → ∃ t, 0 < t ∧ steps δ t (M.cfg n) = some (M.cfg n')
  halt : ∀ n, M.F n = .halt → Halts δ (M.cfg n)
  toF : ∀ n, (M.toF n).toCfg = M.cfg n
  parse : ∀ c n, M.parse c = some n → M.cfg n = c.toCfg

/-- A list of cells without its trailing blank cells. -/
def trim (l : List Bool) : List Bool := (l.reverse.dropWhile (· == false)).reverse

theorem app_append (v w : List Bool) (X : Tape) : app (v ++ w) X = app v (app w X) := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.cons_append, app_cons, ih]

theorem app_trim (l : List Bool) : app (trim l) blank = app l blank := by
  have key : ∀ (r : List Bool), app ((r.dropWhile (· == false)).reverse) blank = app r.reverse blank := by
    intro r
    induction r with
    | nil => rfl
    | cons a r ih =>
      cases a with
      | false =>
        simp only [List.dropWhile_cons, beq_self_eq_true, ite_true, List.reverse_cons, app_append]
        rw [ih]; simp only [app_cons, app_nil, cons_false_blank]
      | true => simp
  simpa [trim] using key l.reverse

/-- Two written-out configurations that differ only by trailing blank cells. -/
def same [DecidableEq Q] (a b : FCfg Q) : Bool :=
  trim a.l == trim b.l && trim a.r == trim b.r && decide (a.st = b.st)

theorem same_toCfg [DecidableEq Q] {a b : FCfg Q} (h : same a b = true) : a.toCfg = b.toCfg := by
  simp only [same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hr⟩, hs⟩ := h
  show (⟨app a.l blank, app a.r blank, a.st⟩ : Cfg Q) = ⟨app b.l blank, app b.r blank, b.st⟩
  rw [← app_trim a.l, ← app_trim a.r, ← app_trim b.l, ← app_trim b.r, hl, hr, hs]

/-- A reader from a decoder: the decoded node is accepted only if it is written out as `c`. -/
def verified [DecidableEq Q] (toF : N → FCfg Q) (dec : FCfg Q → Option N) (c : FCfg Q) : Option N :=
  match dec c with
  | some n => if same (toF n) c then some n else none
  | none => none

theorem verified_sound [DecidableEq Q] {cfg : N → Cfg Q} {toF : N → FCfg Q} (htoF : ∀ n, (toF n).toCfg = cfg n)
    {dec : FCfg Q → Option N} {c : FCfg Q} {n : N} (h : verified toF dec c = some n) : cfg n = c.toCfg := by
  unfold verified at h
  cases e : dec c with
  | none => rw [e] at h; cases h
  | some m =>
    rw [e] at h
    dsimp only at h
    split at h
    · next hs => cases h; rw [← htoF]; exact same_toCfg hs
    · cases h

/-- A state of the hybrid run: a node, or a written-out configuration. -/
inductive HS (Q N : Type) where
  | node (n : N)
  | raw (c : FCfg Q)

/-- The outcome of one hybrid move. -/
inductive HRes (Q N : Type) where
  | next (s : HS Q N)
  | halt

section
variable (δ : Q → Bool → Option (Bool × Dir × Q)) (M : Model Q N)

def HS.cfg : HS Q N → Cfg Q
  | .node n => M.cfg n
  | .raw c => c.toCfg

/-- One machine step on a written-out configuration, then an attempt to read it as a node. -/
def rawStep (c : FCfg Q) : HRes Q N :=
  match fstep δ c with
  | none => .halt
  | some c' =>
    match M.parse c' with
    | some n => .next (.node n)
    | none => .next (.raw c')

/-- One hybrid move: `F` where it is defined, a machine step otherwise. -/
def hstep : HS Q N → HRes Q N
  | .node n =>
    match M.F n with
    | .next n' => .next (.node n')
    | .halt => .halt
    | .stuck => rawStep δ M (M.toF n)
  | .raw c => rawStep δ M c

/-- `k` hybrid moves. -/
def hrun : Nat → HS Q N → HRes Q N
  | 0, s => .next s
  | k + 1, s =>
    match hstep δ M s with
    | .next s' => hrun k s'
    | .halt => .halt

/-- `k` moves of `F` alone. -/
def orbit : Nat → N → Res N
  | 0, n => .next n
  | k + 1, n =>
    match M.F n with
    | .next n' => orbit k n'
    | r => r

variable {δ M}

theorem step_one {c d : Cfg Q} (h : step δ c = some d) : steps δ 1 c = some d := by
  rw [steps_succ_of_step δ 0 h]; rfl

theorem rawStep_next (hM : M.Sound δ) {c : FCfg Q} {s : HS Q N} (h : rawStep δ M c = .next s) :
    steps δ 1 c.toCfg = some (s.cfg M) := by
  unfold rawStep at h
  cases e : fstep δ c with
  | none => rw [e] at h; cases h
  | some c' =>
    rw [e] at h
    dsimp only at h
    have hs : step δ c.toCfg = some c'.toCfg := by rw [FCfg.step_eq, e]; rfl
    cases ep : M.parse c' with
    | some n =>
      rw [ep] at h; cases h
      show steps δ 1 c.toCfg = some (M.cfg n)
      rw [hM.parse c' n ep]; exact step_one hs
    | none =>
      rw [ep] at h; cases h
      exact step_one hs

theorem rawStep_halt {c : FCfg Q} (h : rawStep δ M c = .halt) : Halts δ c.toCfg := by
  unfold rawStep at h
  cases e : fstep δ c with
  | none => exact ⟨0, c.toCfg, rfl, by rw [FCfg.step_eq, e]; rfl⟩
  | some c' =>
    rw [e] at h
    dsimp only at h
    cases ep : M.parse c' <;> rw [ep] at h <;> cases h

theorem hstep_next (hM : M.Sound δ) {s s' : HS Q N} (h : hstep δ M s = .next s') :
    ∃ t, 0 < t ∧ steps δ t (s.cfg M) = some (s'.cfg M) := by
  cases s with
  | node n =>
    dsimp only [hstep] at h
    cases e : M.F n with
    | next n' => rw [e] at h; cases h; exact hM.next n n' e
    | halt => rw [e] at h; cases h
    | stuck =>
      rw [e] at h
      have := rawStep_next hM h
      rw [hM.toF] at this
      exact ⟨1, by omega, this⟩
  | raw c => exact ⟨1, by omega, rawStep_next hM h⟩

theorem hstep_halt (hM : M.Sound δ) {s : HS Q N} (h : hstep δ M s = .halt) : Halts δ (s.cfg M) := by
  cases s with
  | node n =>
    dsimp only [hstep] at h
    cases e : M.F n with
    | next n' => rw [e] at h; cases h
    | halt => exact hM.halt n e
    | stuck =>
      rw [e] at h
      have := rawStep_halt h
      rw [hM.toF] at this
      exact this
  | raw c => exact rawStep_halt h

theorem halts_back {a : Nat} {c c' : Cfg Q} (h : steps δ a c = some c') (hh : Halts δ c') : Halts δ c := by
  obtain ⟨b, d, h1, h2⟩ := hh
  exact ⟨a + b, d, steps_seq δ h h1, h2⟩

theorem hrun_next (hM : M.Sound δ) : ∀ k (s s' : HS Q N), hrun δ M k s = .next s' →
    ∃ t, k ≤ t ∧ steps δ t (s.cfg M) = some (s'.cfg M)
  | 0, s, s', h => by cases h; exact ⟨0, Nat.le_refl 0, rfl⟩
  | k + 1, s, s', h => by
    unfold hrun at h
    cases e : hstep δ M s with
    | next s₁ =>
      rw [e] at h
      obtain ⟨a, ha, h1⟩ := hstep_next hM e
      obtain ⟨b, hb, h2⟩ := hrun_next hM k s₁ s' h
      exact ⟨a + b, by omega, steps_seq δ h1 h2⟩
    | halt => rw [e] at h; cases h

theorem hrun_halt (hM : M.Sound δ) : ∀ k (s : HS Q N), hrun δ M k s = .halt → Halts δ (s.cfg M)
  | 0, s, h => by cases h
  | k + 1, s, h => by
    unfold hrun at h
    cases e : hstep δ M s with
    | next s₁ =>
      rw [e] at h
      obtain ⟨a, _, h1⟩ := hstep_next hM e
      exact halts_back h1 (hrun_halt hM k s₁ h)
    | halt => exact hstep_halt hM e

/-- **Halts iff the hybrid run halts**, with no hypothesis. -/
theorem halts_iff (hM : M.Sound δ) (s : HS Q N) : Halts δ (s.cfg M) ↔ ∃ k, hrun δ M k s = .halt := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => not_halts_of_forall δ ?_ hh
    refine forall_of_unbounded δ (fun m => ∃ c, steps δ m (s.cfg M) = some c) (fun k => ?_) (fun _ h => h)
    cases e : hrun δ M k s with
    | next s' =>
      obtain ⟨t, ht, h⟩ := hrun_next hM k s s' e
      exact ⟨t, ht, _, h⟩
    | halt => exact absurd ⟨k, e⟩ hno
  · rintro ⟨k, hk⟩; exact hrun_halt hM k s hk

/-- While the orbit of `F` is not stuck, the hybrid run is the orbit. -/
theorem hrun_orbit : ∀ k (n n' : N), orbit M k n = .next n' → hrun δ M k (.node n) = .next (.node n')
  | 0, n, n', h => by cases h; rfl
  | k + 1, n, n', h => by
    dsimp only [orbit] at h
    dsimp only [hrun, hstep]
    cases e : M.F n with
    | next n₁ => rw [e] at h; exact hrun_orbit k n₁ n' h
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h

/-- An orbit of `F` that halts before it gets stuck is a halting hybrid run. -/
theorem hrun_orbit_halt : ∀ k (n : N), orbit M k n = .halt → hrun δ M k (.node n) = .halt
  | 0, n, h => by cases h
  | k + 1, n, h => by
    dsimp only [orbit] at h
    dsimp only [hrun, hstep]
    cases e : M.F n with
    | next n₁ => rw [e] at h; exact hrun_orbit_halt k n₁ h
    | halt => rfl
    | stuck => rw [e] at h; cases h

end

end Hybrid
end TM
