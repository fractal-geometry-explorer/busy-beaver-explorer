import Machine
import TM.RSim

/-!
# 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF: the checked accelerated simulator in parts

`TM/RSim.lean` proves every move and every jump of its run.  Here the run is cut: `part` starts the simulator afresh at a
given configuration and makes a given number of its moves; `far_runs` joins parts that Lean evaluates at the same time, when
each one ends in the configuration where the next one starts.
-/

namespace H99431

open TM TM.RS

deriving instance Hashable for St

abbrev Con := SCfg St

/-- `m` moves of the simulator from `c`: where it stops, and after how many machine steps. -/
def part (m : Nat) (c : Con) : Con × Nat :=
  let r := runTo trans (10 ^ 250) m ({ c := c, n := 0, h := rfl, ctx := {} } : RunSt trans (c.den v0))
  (r.c, r.n)

theorem part_sound (m : Nat) (c : Con) : steps (part m c).2 (c.den v0) = some ((part m c).1.den v0) :=
  (runTo trans (10 ^ 250) m ({ c := c, n := 0, h := rfl, ctx := {} } : RunSt trans (c.den v0))).h

/-! ## Configurations as text -/

/-- `101:7 0:1` is the run of 7 copies of `101`, then one `0`. -/
def side (s : String) : RS.Side :=
  (s.splitOn " ").filterMap fun x => match x.splitOn ":" with
    | [w, n] => some (w.toList.map (· == '1'), Lin.k n.toNat!)
    | _ => none

/-- The state, the left rope, the left buffer, the right buffer and the right rope, with `|` between them. -/
def con (s : String) : Con :=
  match s.splitOn "|" with
  | [q, L, l, r, R] =>
    ⟨side L, l.toList.map (· == '1'), r.toList.map (· == '1'), side R,
      match q with | "A" => .A | "B" => .B | "C" => .C | "D" => .D | "E" => .E | _ => .F⟩
  | _ => ⟨[], [], [], [], .A⟩

/-! ## The parts at the same time -/

/-- The parts from `c` on, each `m` moves long, as tasks; each gives its steps, or `none` if it misses its end. -/
def parts (m : Nat) : Con → List Con → List (Task (Option Nat))
  | _, [] => []
  | c, d :: ds => Task.spawn (fun _ => let r := part m c; if r.1 = d then some r.2 else none) :: parts m d ds

def total : List (Task (Option Nat)) → Option Nat
  | [] => some 0
  | t :: ts => match t.get, total ts with
    | some a, some b => some (a + b)
    | _, _ => none

theorem parts_sound (m : Nat) : ∀ (ds : List Con) (c : Con) (n : Nat), total (parts m c ds) = some n →
    ∃ d : Con, steps n (c.den v0) = some (d.den v0)
  | [], c, n, h => by cases h; exact ⟨c, rfl⟩
  | d :: ds, c, n, h => by
    simp only [parts, total] at h
    split at h
    · next a b ha hb =>
      cases h
      split at ha
      · next e =>
        cases ha
        obtain ⟨d', h2⟩ := parts_sound m ds d b hb
        exact ⟨d', steps_seq trans (e ▸ part_sound m c) h2⟩
      · cases ha
    · cases h

/-- **What the parts give**, from blank tape. -/
theorem far_runs (m : Nat) (ds : List Con) {K : Nat}
    (h : decide (K ≤ (total (parts m ⟨[], [], [], [], .A⟩ ds)).getD 0) = true) : ∃ c, steps K init = some c := by
  have h := of_decide_eq_true h
  cases e : total (parts m ⟨[], [], [], [], .A⟩ ds) with
  | none => rw [e] at h; cases (Nat.le_zero.mp h : K = 0); exact ⟨_, rfl⟩
  | some n =>
    rw [e] at h
    obtain ⟨d, hs⟩ := parts_sound m ds _ n e
    have h : K ≤ n := h
    exact steps_le trans (b := n - K) (steps_congr trans (by omega) hs)

end H99431
