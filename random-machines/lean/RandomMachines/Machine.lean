import Mathlib

/-!
# Two-symbol Turing machines on a bi-infinite tape

`n`-state, 2-symbol machines, run from a blank tape.  Halting is built into the
transition table: an entry is either an action (write a bit, move, go to a state)
or `none`, which means "halt".  This matches the random models used in the
project:

* `Table n`  : a table with possible halts, `Key n → Option (Act n)`;
* `HTable n` : a halt-free table, `Key n → Act n`.

A halt-free table runs forever.  `HTable.used H` is the set `U` of transition
keys `(state, symbol read)` that its infinite run ever consults.
-/

namespace RandomMachines

/-- Head movement. -/
inductive Dir
  | L
  | R
  deriving DecidableEq, Repr

instance : Fintype Dir := ⟨{Dir.L, Dir.R}, by intro d; cases d <;> simp⟩

instance : Inhabited Dir := ⟨Dir.L⟩

@[simp] lemma Dir.card : Fintype.card Dir = 2 := rfl

/-- A non-halting action: the bit to write, the move, the next state. -/
abbrev Act (n : ℕ) := Bool × Dir × Fin n

/-- A transition key: the current state and the symbol under the head. -/
abbrev Key (n : ℕ) := Fin n × Bool

/-- A transition table in which `none` means halt. -/
abbrev Table (n : ℕ) := Key n → Option (Act n)

/-- A halt-free transition table. -/
abbrev HTable (n : ℕ) := Key n → Act n

lemma card_act (n : ℕ) : Fintype.card (Act n) = 4 * n := by
  simp [Fintype.card_prod]; ring

lemma card_key (n : ℕ) : Fintype.card (Key n) = 2 * n := by
  simp [Fintype.card_prod]; ring

/-- A machine configuration: state, tape contents and head position. -/
structure Config (n : ℕ) where
  state : Fin n
  tape : ℤ → Bool
  head : ℤ

variable {n : ℕ}

namespace Config

/-- The transition key consulted in configuration `c`. -/
def key (c : Config n) : Key n := (c.state, c.tape c.head)

/-- Carry out an action. -/
def apply (c : Config n) (a : Act n) : Config n where
  state := a.2.2
  tape := Function.update c.tape c.head a.1
  head := match a.2.1 with
    | Dir.L => c.head - 1
    | Dir.R => c.head + 1

/-- The start configuration: state `0`, blank (all-`false`) tape, head at `0`. -/
def init [NeZero n] : Config n := ⟨0, fun _ => false, 0⟩

@[simp] lemma apply_state (c : Config n) (a : Act n) : (c.apply a).state = a.2.2 := rfl

end Config

variable [NeZero n]

namespace Table

/-- One step; `none` once the machine halts. -/
def step (T : Table n) (c : Config n) : Option (Config n) := (T c.key).map c.apply

/-- The configuration after `k` steps, or `none` if the machine halted earlier. -/
def run (T : Table n) : ℕ → Option (Config n)
  | 0 => some Config.init
  | k + 1 => (T.run k).bind T.step

/-- The machine halts from the blank tape. -/
def Halts (T : Table n) : Prop := ∃ k, T.run k = none

@[simp] lemma run_zero (T : Table n) : T.run 0 = some Config.init := rfl
@[simp] lemma run_succ (T : Table n) (k : ℕ) : T.run (k + 1) = (T.run k).bind T.step := rfl

/-- Once halted, a machine stays halted. -/
lemma run_eq_none_of_le {T : Table n} {j k : ℕ} (hjk : j ≤ k) (h : T.run j = none) :
    T.run k = none := by
  induction hjk with
  | refl => exact h
  | step _ ih => simp [ih]

end Table

namespace HTable

/-- The configuration after `k` steps of a halt-free machine. -/
def run (H : HTable n) : ℕ → Config n
  | 0 => Config.init
  | k + 1 => (H.run k).apply (H (H.run k).key)

@[simp] lemma run_zero (H : HTable n) : H.run 0 = Config.init := rfl
@[simp] lemma run_succ (H : HTable n) (k : ℕ) :
    H.run (k + 1) = (H.run k).apply (H (H.run k).key) := rfl

/-- `U`: the set of transition keys that the infinite run ever consults. -/
noncomputable def used (H : HTable n) : Finset (Key n) := by
  classical exact Finset.univ.filter fun τ => ∃ k, (H.run k).key = τ

@[simp] lemma mem_used {H : HTable n} {τ : Key n} : τ ∈ H.used ↔ ∃ k, (H.run k).key = τ := by
  classical simp [used]

/-- Turn the keys in `S` into halting transitions. -/
def withHalts (H : HTable n) (S : Finset (Key n)) : Table n :=
  fun τ => if τ ∈ S then none else some (H τ)

/-- View a halt-free table as a table. -/
def toTable (H : HTable n) : Table n := fun τ => some (H τ)

end HTable

end RandomMachines
