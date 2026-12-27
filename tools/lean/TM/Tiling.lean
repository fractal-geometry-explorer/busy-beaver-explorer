import TM.Basic
import TM.MacroRules

/-!
# Checked tilings: a sweep transducer whose states are crossing sequences is the machine's run

`tools/sweep-transducer` learns, from a run, a one-way transducer for the sweeps of a machine.  Its states are
*crossing sequences*: the states in which the head crosses one cell boundary during a sweep, in time order.  A
transition is a *cell tile* `(s, a, b, t)`: with crossing sequence `s` on the near boundary of a cell holding `a`,
the cell ends up holding `b` and the far boundary has crossing sequence `t`.  This file proves the classical fact
(Shepherdson 1959, Hennie 1965) that makes such a transducer a statement about the machine, for any machine `δ`:

* `Tile δ side ls w rs w'` says what the block of cells `w` does, in every tape around it, when the head crosses its
  left boundary with the states `ls` and its right boundary with the states `rs` (time order, the state after each
  crossing, starting with the head outside on `side`): every visit of the head to the block starts with the next
  state of the boundary it enters through and ends on the boundary and in the state the sequences say, and after
  the last visit the block holds `w'`.  It is defined from runs of the machine (`Run`), which hold for all tapes
  `L`, `R` beyond the block.
* `Tile.append` (left-to-right) and `Tile.appendR` (right-to-left): two tiles that agree on the crossing sequence of
  their shared boundary make a tile of the two blocks side by side.  The visits to the pair are the visits to the
  two blocks, played against each other across the shared boundary.
* `check` decides a tile of one cell by running the table on it; `check_sound`.
* `Path T s u u' t`: the transducer with transitions `T` goes from `s` to `t` reading `u` and writing `u'`.
  `path_tileR` / `path_tileL`: if every transition is a tile of its cell, every path is a tile of its word.
  So a checked transducer describes the machine exactly on every input it accepts.
* `Tile.seq`: tiles compose in time.  `excursionR`, `excursionL`: a sweep, a checked *turn tile* (the turning
  cell with the crossings of the arriving and of the leaving sweep on one side and none on the other) and the
  sweep back are one tile: the head goes out over a word, turns and comes back, never passing the turning cell.
* `Tile.run`, `Run.cross`, and their mirrors: a path between crossing sequences of length one is an ordinary run of
  the machine across the word, and a cycle is a block rewrite `u^k → u'^k`.

Words are in tape order (left to right) everywhere.  A rightward sweep has its near boundary on the left and reads
its word in tape order; a leftward sweep has its near boundary on the right and reads its word reversed.
-/

namespace TM.Tiling

open TM

variable {Q : Type}

/-- A side of a block of cells. -/
inductive Side where
  | L | R
  deriving DecidableEq, Repr

/-- A configuration that depends on the tape beyond a block: left stream, right stream. -/
abbrev Fam (Q : Type) := Tape → Tape → Cfg Q

/-- The head has just entered the block `w` from `side` in state `q`: on the first cell of `w` (from the left) or
on its last cell (from the right; `TM.lcfg L R q` is the head on the first cell of the left stream).  For the empty block the head is on the first cell beyond it. -/
def ent : Side → List Bool → Q → Fam Q
  | .L, w, q => fun L R => ⟨L, app w R, q⟩
  | .R, w, q => fun L R => lcfg (app w.reverse L) R q

/-- The head has just left the block through `side` in state `q`, and the block holds `w`. -/
def ext : Side → List Bool → Q → Fam Q
  | .R, w, q => fun L R => ⟨app w.reverse L, R, q⟩
  | .L, w, q => fun L R => lcfg L (app w R) q

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- Some fixed number of steps takes `f L R` to `g L R`, whatever the streams `L` and `R` are. -/
def Go (f g : Fam Q) : Prop := ∃ n, ∀ L R, steps δ n (f L R) = some (g L R)

theorem Go.refl (f : Fam Q) : Go δ f f := ⟨0, fun _ _ => rfl⟩

variable {δ}

theorem Go.trans {f g h : Fam Q} (h₁ : Go δ f g) (h₂ : Go δ g h) : Go δ f h := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨n + m, fun L R => steps_seq δ (hn L R) (hm L R)⟩

/-- A run in a larger context: the streams may be any functions of the outer streams. -/
theorem Go.ctx {f g : Fam Q} (h : Go δ f g) (a b : Tape → Tape) :
    Go δ (fun L R => f (a L) (b R)) (fun L R => g (a L) (b R)) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun L R => hn (a L) (b R)⟩

variable (δ)

/-- One visit of the head to the block `w`: it enters from side `e` in state `p` and leaves through side `x` in
state `q` (the state after the crossing), and the block then holds `w'`.  For all tapes beyond the block. -/
def Run (e : Side) (p : Q) (w : List Bool) (x : Side) (q : Q) (w' : List Bool) : Prop :=
  Go δ (ent e w p) (ext x w' q)

/-- `Tile δ side ls w rs w'`: with the head outside the block `w` on `side`, the remaining crossings of the left
boundary are `ls` and those of the right boundary are `rs`, and when both are used up the block holds `w'`.
A rightward sweep over `w` is `Tile δ .L ls w rs w'`, a leftward one `Tile δ .R ls w rs w'`. -/
inductive Tile : Side → List Q → List Bool → List Q → List Bool → Prop
  | done (side : Side) (w : List Bool) : Tile side [] w [] w
  | LR {p q : Q} {w w₁ w' : List Bool} {ls rs : List Q} :
      Run δ .L p w .R q w₁ → Tile .R ls w₁ rs w' → Tile .L (p :: ls) w (q :: rs) w'
  | LL {p q : Q} {w w₁ w' : List Bool} {ls rs : List Q} :
      Run δ .L p w .L q w₁ → Tile .L ls w₁ rs w' → Tile .L (p :: q :: ls) w rs w'
  | RL {p q : Q} {w w₁ w' : List Bool} {ls rs : List Q} :
      Run δ .R p w .L q w₁ → Tile .L ls w₁ rs w' → Tile .R (q :: ls) w (p :: rs) w'
  | RR {p q : Q} {w w₁ w' : List Bool} {ls rs : List Q} :
      Run δ .R p w .R q w₁ → Tile .R ls w₁ rs w' → Tile .R ls w (p :: q :: rs) w'

/-- The head is inside the block (it got there by `f`); the remaining crossings are `ls` and `rs`. -/
def Inside (f : Fam Q) (ls : List Q) (rs : List Q) (w' : List Bool) : Prop :=
  (∃ q w₁ rs', rs = q :: rs' ∧ Go δ f (ext .R w₁ q) ∧ Tile δ .R ls w₁ rs' w') ∨
  (∃ q w₁ ls', ls = q :: ls' ∧ Go δ f (ext .L w₁ q) ∧ Tile δ .L ls' w₁ rs w')

variable {δ}

theorem inside_of_tileL {p : Q} {ls rs : List Q} {w w' : List Bool} (h : Tile δ .L (p :: ls) w rs w') :
    Inside δ (ent .L w p) ls rs w' := by
  cases h with
  | LR hr ht => exact .inl ⟨_, _, _, rfl, hr, ht⟩
  | LL hr ht => exact .inr ⟨_, _, _, rfl, hr, ht⟩

theorem inside_of_tileR {p : Q} {ls rs : List Q} {w w' : List Bool} (h : Tile δ .R ls w (p :: rs) w') :
    Inside δ (ent .R w p) ls rs w' := by
  cases h with
  | RL hr ht => exact .inr ⟨_, _, _, rfl, hr, ht⟩
  | RR hr ht => exact .inl ⟨_, _, _, rfl, hr, ht⟩

theorem tileL_of_inside {p : Q} {ls rs : List Q} {w w' : List Bool} (h : Inside δ (ent .L w p) ls rs w') :
    Tile δ .L (p :: ls) w rs w' := by
  rcases h with ⟨q, w₁, rs', rfl, hr, ht⟩ | ⟨q, w₁, ls', rfl, hr, ht⟩
  · exact .LR hr ht
  · exact .LL hr ht

theorem tileR_of_inside {p : Q} {ls rs : List Q} {w w' : List Bool} (h : Inside δ (ent .R w p) ls rs w') :
    Tile δ .R ls w (p :: rs) w' := by
  rcases h with ⟨q, w₁, rs', rfl, hr, ht⟩ | ⟨q, w₁, ls', rfl, hr, ht⟩
  · exact .RR hr ht
  · exact .RL hr ht

/-! ## Two blocks side by side -/

theorem entL_append (u v : List Bool) (p : Q) :
    (fun L R => ent .L u p L (app v R)) = ent .L (u ++ v) p := by
  funext L R; simp [ent, app_app]

theorem entR_append (u v : List Bool) (p : Q) :
    (fun L R => ent .R v p (app u.reverse L) R) = ent .R (u ++ v) p := by
  funext L R; simp [ent, app_app]

theorem extR_append (u v : List Bool) (q : Q) :
    (fun L R => ext .R v q (app u.reverse L) R) = ext .R (u ++ v) q := by
  funext L R; simp [ext, app_app]

theorem extL_append (u v : List Bool) (q : Q) :
    (fun L R => ext .L u q L (app v R)) = ext .L (u ++ v) q := by
  funext L R; simp [ext, app_app]

mutual

/-- Two tiles of a rightward sweep that agree on the shared boundary. -/
theorem Tile.append {ls ms rs : List Q} {u u' v v' : List Bool}
    (h₁ : Tile δ .L ls u ms u') (h₂ : Tile δ .L ms v rs v') : Tile δ .L ls (u ++ v) rs (u' ++ v') := by
  cases h₁ with
  | done =>
    cases h₂ with
    | done => exact .done _ _
  | @LR p m _ u₁ _ ls' ms' hr ht =>
    have hg : Go δ (ent .L (u ++ v) p) (fun L R => ent .L v m (app u₁.reverse L) R) := by
      have := hr.ctx id (app v)
      rwa [show (fun L R => ent .L u p (id L) (app v R)) = ent .L (u ++ v) p from entL_append u v p] at this
    exact tileL_of_inside (Tile.enterRight hg ht (inside_of_tileL h₂))
  | @LL p q _ u₁ _ ls' _ hr ht =>
    have hg : Run δ .L p (u ++ v) .L q (u₁ ++ v) := by
      have := hr.ctx id (app v)
      rwa [show (fun L R => ent .L u p (id L) (app v R)) = ent .L (u ++ v) p from entL_append u v p,
        show (fun L R => ext .L u₁ q (id L) (app v R)) = ext .L (u₁ ++ v) q from extL_append u₁ v q] at this
    exact .LL hg (Tile.append ht h₂)
termination_by ls.length + ms.length + rs.length

/-- Two tiles of a leftward sweep that agree on the shared boundary. -/
theorem Tile.appendR {ls ms rs : List Q} {u u' v v' : List Bool}
    (h₁ : Tile δ .R ls u ms u') (h₂ : Tile δ .R ms v rs v') : Tile δ .R ls (u ++ v) rs (u' ++ v') := by
  cases h₂ with
  | done =>
    cases h₁ with
    | done => exact .done _ _
  | @RL p m _ v₁ _ ms' rs' hr ht =>
    have hg : Go δ (ent .R (u ++ v) p) (fun L R => ent .R u m L (app v₁ R)) := by
      have := hr.ctx (app u.reverse) id
      rwa [show (fun L R => ent .R v p (app u.reverse L) (id R)) = ent .R (u ++ v) p from entR_append u v p] at this
    exact tileR_of_inside (Tile.enterLeft hg (inside_of_tileR h₁) ht)
  | @RR p q _ v₁ _ _ rs' hr ht =>
    have hg : Run δ .R p (u ++ v) .R q (u ++ v₁) := by
      have := hr.ctx (app u.reverse) id
      rwa [show (fun L R => ent .R v p (app u.reverse L) (id R)) = ent .R (u ++ v) p from entR_append u v p,
        show (fun L R => ext .R v₁ q (app u.reverse L) (id R)) = ext .R (u ++ v₁) q from extR_append u v₁ q] at this
    exact .RR hg (Tile.appendR h₁ ht)
termination_by ls.length + ms.length + rs.length

/-- The head is in the right block, having crossed the shared boundary rightwards in state `m`. -/
theorem Tile.enterRight {f : Fam Q} {ls ms rs : List Q} {u₁ u' v₁ v' : List Bool} {m : Q}
    (hf : Go δ f (fun L R => ent .L v₁ m (app u₁.reverse L) R))
    (h₁ : Tile δ .R ls u₁ ms u') (h₂ : Inside δ (ent .L v₁ m) ms rs v') : Inside δ f ls rs (u' ++ v') := by
  rcases h₂ with ⟨q, v₂, rs', rfl, hr, ht⟩ | ⟨q, v₂, ms', rfl, hr, ht⟩
  · refine .inl ⟨q, u₁ ++ v₂, rs', rfl, ?_, Tile.appendR h₁ ht⟩
    have := hf.trans (hr.ctx (app u₁.reverse) id)
    rwa [show (fun L R => ext .R v₂ q (app u₁.reverse L) (id R)) = ext .R (u₁ ++ v₂) q from
      extR_append u₁ v₂ q] at this
  · exact Tile.enterLeft (hf.trans (hr.ctx (app u₁.reverse) id)) (inside_of_tileR h₁) ht
termination_by ls.length + ms.length + rs.length

/-- The head is in the left block, having crossed the shared boundary leftwards in state `m`. -/
theorem Tile.enterLeft {f : Fam Q} {ls ms rs : List Q} {u₁ u' v₁ v' : List Bool} {m : Q}
    (hf : Go δ f (fun L R => ent .R u₁ m L (app v₁ R)))
    (h₁ : Inside δ (ent .R u₁ m) ls ms u') (h₂ : Tile δ .L ms v₁ rs v') : Inside δ f ls rs (u' ++ v') := by
  rcases h₁ with ⟨q, u₂, ms', rfl, hr, ht⟩ | ⟨q, u₂, ls', rfl, hr, ht⟩
  · exact Tile.enterRight (hf.trans (hr.ctx id (app v₁))) ht (inside_of_tileL h₂)
  · refine .inr ⟨q, u₂ ++ v₁, ls', rfl, ?_, Tile.append ht h₂⟩
    have := hf.trans (hr.ctx id (app v₁))
    rwa [show (fun L R => ext .L u₂ q (id L) (app v₁ R)) = ext .L (u₂ ++ v₁) q from
      extL_append u₂ v₁ q] at this
termination_by ls.length + ms.length + rs.length

end

/-- The empty block lets every crossing through unchanged. -/
theorem Tile.nil : ∀ (s : List Q) (side : Side), Tile δ side s [] s []
  | [], side => .done side []
  | p :: s, .L => .LR (show Run δ .L p [] .R p [] from Go.refl δ _) (Tile.nil s .R)
  | p :: s, .R => .RL (show Run δ .R p [] .L p [] from Go.refl δ _) (Tile.nil s .L)

/-! ## One sweep after another -/

/-- The other side. -/
def Side.flip : Side → Side
  | .L => .R
  | .R => .L

/-- The side the head is on after a tile that starts on `e` with left crossings `ls`. -/
def fin (e : Side) (ls : List Q) : Side := if ls.length % 2 = 0 then e else e.flip

/-- Tiles compose in time: if the head, after the crossings of the first tile, goes on with those of the second,
the crossing sequences are concatenated. -/
theorem Tile.seq {e : Side} {ls rs ls₂ rs₂ : List Q} {w w₁ w₂ : List Bool}
    (h₁ : Tile δ e ls w rs w₁) (h₂ : Tile δ (fin e ls) ls₂ w₁ rs₂ w₂) :
    Tile δ e (ls ++ ls₂) w (rs ++ rs₂) w₂ := by
  induction h₁ with
  | done side w => simpa [fin] using h₂
  | @LR p q w w' w'' ls rs hr _ ih =>
    refine .LR hr (ih ?_)
    have e : fin Side.R ls = fin Side.L (p :: ls) := by
      unfold fin; simp only [List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one ls.length with h | h <;>
        simp [h, Nat.add_mod, Side.flip]
    rw [e]; exact h₂
  | @LL p q w w' w'' ls rs hr _ ih =>
    refine .LL hr (ih ?_)
    have e : fin Side.L ls = fin Side.L (p :: q :: ls) := by
      unfold fin; simp only [List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one ls.length with h | h <;>
        simp [h, Nat.add_mod]
    rw [e]; exact h₂
  | @RL p q w w' w'' ls rs hr _ ih =>
    refine .RL hr (ih ?_)
    have e : fin Side.L ls = fin Side.R (q :: ls) := by
      unfold fin; simp only [List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one ls.length with h | h <;>
        simp [h, Nat.add_mod, Side.flip]
    rw [e]; exact h₂
  | @RR p q w w' w'' ls rs hr _ ih => exact .RR hr (ih h₂)

/-! ## One cell -/

theorem run_cell_R {p s : Q} {a b : Bool} (h : δ p a = some (b, .R, s)) (e : Side) :
    Run δ e p [a] .R s [b] := by
  refine ⟨1, fun L R => ?_⟩
  cases e <;> simp [ent, ext, lcfg, steps, step, h]

theorem run_cell_L {p s : Q} {a b : Bool} (h : δ p a = some (b, .L, s)) (e : Side) :
    Run δ e p [a] .L s [b] := by
  refine ⟨1, fun L R => ?_⟩
  cases e <;> simp [ent, ext, lcfg, steps, step, h]

/-- Remove the state `s` from the front of a crossing sequence. -/
def pop [DecidableEq Q] (s : Q) : List Q → Option (List Q)
  | q :: l => if q = s then some l else none
  | [] => none

theorem pop_eq [DecidableEq Q] {s : Q} {l l' : List Q} (h : pop s l = some l') : l = s :: l' := by
  cases l with
  | nil => simp [pop] at h
  | cons q l =>
    by_cases hq : q = s
    · simp [pop, hq] at h; rw [hq, h]
    · simp [pop, hq] at h

/-- The state in which the head enters from `side`: the next crossing of that boundary. -/
def enter : Side → List Q → List Q → Option (Q × List Q × List Q)
  | .L, p :: ls, rs => some (p, ls, rs)
  | .R, ls, p :: rs => some (p, ls, rs)
  | _, _, _ => none

variable (δ) in
/-- One step of the table on a single cell: the head leaves, and the crossing must be the next one of the boundary
it leaves through. -/
def move [DecidableEq Q] (p : Q) (a : Bool) (ls rs : List Q) : Option (Side × List Q × Bool × List Q) :=
  match δ p a with
  | none => none
  | some (b, .R, s) => (pop s rs).map fun rs' => (.R, ls, b, rs')
  | some (b, .L, s) => (pop s ls).map fun ls' => (.L, ls', b, rs)

variable (δ) in
/-- Run the table on one cell holding `a`, with the head outside on `side` and the crossing sequences `ls` (left
boundary) and `rs` (right boundary) still to come; the cell's last symbol if every crossing matches. -/
def check [DecidableEq Q] : Nat → Side → List Q → Bool → List Q → Option Bool
  | 0, _, ls, a, rs => if ls.isEmpty && rs.isEmpty then some a else none
  | n + 1, side, ls, a, rs =>
    if ls.isEmpty && rs.isEmpty then some a else
    match enter side ls rs with
    | none => none
    | some (p, ls₁, rs₁) =>
      match move δ p a ls₁ rs₁ with
      | none => none
      | some (side', ls₂, b, rs₂) => check n side' ls₂ b rs₂

theorem check_sound [DecidableEq Q] : ∀ (n : Nat) (side : Side) (ls : List Q) (a : Bool) (rs : List Q) (b : Bool),
    check δ n side ls a rs = some b → Tile δ side ls [a] rs [b] := by
  have hdone : ∀ (side : Side) (ls rs : List Q) (a b : Bool), (ls.isEmpty && rs.isEmpty) = true → some a = some b →
      Tile δ side ls [a] rs [b] := by
    intro side ls rs a b he hab
    simp only [Bool.and_eq_true, List.isEmpty_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    cases hab
    exact .done _ _
  intro n
  induction n with
  | zero =>
    intro side ls a rs b h
    simp only [check] at h
    by_cases he : (ls.isEmpty && rs.isEmpty) = true
    · simp only [he, ite_true] at h; exact hdone _ _ _ _ _ he h
    · simp only [he] at h; cases h
  | succ n ih =>
    intro side ls a rs b h
    simp only [check] at h
    by_cases he : (ls.isEmpty && rs.isEmpty) = true
    · simp only [he, ite_true] at h; exact hdone _ _ _ _ _ he h
    · simp only [he] at h
      cases hen : enter side ls rs with
      | none => simp [hen] at h
      | some x =>
        obtain ⟨p, ls₁, rs₁⟩ := x
        simp only [hen] at h
        cases hm : move δ p a ls₁ rs₁ with
        | none => simp [hm] at h
        | some y =>
          obtain ⟨side', ls₂, c, rs₂⟩ := y
          simp only [hm] at h
          have ht := ih _ _ _ _ _ h
          -- what the move was
          have hmv : (∃ s, δ p a = some (c, .R, s) ∧ side' = .R ∧ ls₂ = ls₁ ∧ rs₁ = s :: rs₂) ∨
              (∃ s, δ p a = some (c, .L, s) ∧ side' = .L ∧ rs₂ = rs₁ ∧ ls₁ = s :: ls₂) := by
            unfold move at hm
            cases hd : δ p a with
            | none => simp [hd] at hm
            | some t =>
              obtain ⟨c', d, s⟩ := t
              cases d with
              | R =>
                simp only [hd] at hm
                cases hp : pop s rs₁ with
                | none => simp [hp] at hm
                | some l =>
                  simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
                  exact .inl ⟨s, rfl, rfl, rfl, pop_eq hp⟩
              | L =>
                simp only [hd] at hm
                cases hp : pop s ls₁ with
                | none => simp [hp] at hm
                | some l =>
                  simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
                  exact .inr ⟨s, rfl, rfl, rfl, pop_eq hp⟩
          cases side with
          | L =>
            cases ls with
            | nil => simp [enter] at hen
            | cons p' ls' =>
              simp only [enter, Option.some.injEq, Prod.mk.injEq] at hen
              obtain ⟨rfl, rfl, rfl⟩ := hen
              rcases hmv with ⟨s, hd, rfl, rfl, rfl⟩ | ⟨s, hd, rfl, rfl, rfl⟩
              · exact .LR (run_cell_R hd .L) ht
              · exact .LL (run_cell_L hd .L) ht
          | R =>
            cases rs with
            | nil => cases ls <;> simp [enter] at hen
            | cons p' rs' =>
              have hen' : p' = p ∧ ls = ls₁ ∧ rs' = rs₁ := by
                cases ls <;> simpa [enter] using hen
              obtain ⟨rfl, rfl, rfl⟩ := hen'
              rcases hmv with ⟨s, hd, rfl, rfl, rfl⟩ | ⟨s, hd, rfl, rfl, rfl⟩
              · exact .RR (run_cell_R hd .R) ht
              · exact .RL (run_cell_L hd .R) ht

/-! ## Transducers -/

/-- A transition of a sweep transducer: crossing sequence on the near side, symbol before the sweep, symbol after,
crossing sequence on the far side. -/
abbrev Trans (Q : Type) := List Q × Bool × Bool × List Q

/-- A run of the transducer `T`: from `s` to `t`, reading `u` and writing `u'`, in the order the sweep meets the
cells. -/
inductive Path (T : List (Trans Q)) : List Q → List Bool → List Bool → List Q → Prop
  | nil (s : List Q) : Path T s [] [] s
  | cons {s t r : List Q} {a b : Bool} {u u' : List Bool} :
      (s, a, b, t) ∈ T → Path T t u u' r → Path T s (a :: u) (b :: u') r

theorem Path.append {T : List (Trans Q)} {s t r : List Q} {u u' v v' : List Bool}
    (h₁ : Path T s u u' t) (h₂ : Path T t v v' r) : Path T s (u ++ v) (u' ++ v') r := by
  induction h₁ with
  | nil => exact h₂
  | cons hm _ ih => exact .cons hm (ih h₂)

/-- A path that returns to its first state can be repeated. -/
theorem Path.rep {T : List (Trans Q)} {s : List Q} {u u' : List Bool} (h : Path T s u u' s) :
    ∀ k : Nat, Path T s (List.replicate k u).flatten (List.replicate k u').flatten s
  | 0 => .nil s
  | k + 1 => by
    simp only [List.replicate_succ, List.flatten_cons]
    exact h.append (Path.rep h k)

section
variable [DecidableEq Q]

/-- Every transition of a rightward transducer is a tile of its cell (near side = left). -/
def checkAllR (δ : Q → Bool → Option (Bool × Dir × Q)) (T : List (Trans Q)) : Bool :=
  T.all fun t => check δ (t.1.length + t.2.2.2.length + 1) .L t.1 t.2.1 t.2.2.2 == some t.2.2.1

/-- Every transition of a leftward transducer is a tile of its cell (near side = right). -/
def checkAllL (δ : Q → Bool → Option (Bool × Dir × Q)) (T : List (Trans Q)) : Bool :=
  T.all fun t => check δ (t.1.length + t.2.2.2.length + 1) .R t.2.2.2 t.2.1 t.1 == some t.2.2.1

/-- A checked rightward transducer: every path from `s` to `t` reading `u` and writing `u'` is the machine's
sweep over `u`, with crossing sequence `s` on the left of the word and `t` on its right. -/
theorem path_tileR {T : List (Trans Q)} (hT : checkAllR δ T = true) {s t : List Q} {u u' : List Bool}
    (h : Path T s u u' t) : Tile δ .L s u t u' := by
  induction h with
  | nil s => exact Tile.nil s .L
  | @cons s t r a b u u' hm _ ih =>
    have := List.all_eq_true.mp hT _ hm
    exact (check_sound _ _ _ _ _ _ (by simpa using this)).append ih

/-- A checked leftward transducer: every path from `s` to `t` reading `u` and writing `u'` (in the order the
sweep meets the cells, right to left) is the machine's sweep over the reverse of `u`, with crossing sequence `s`
on the right of the word and `t` on its left. -/
theorem path_tileL {T : List (Trans Q)} (hT : checkAllL δ T = true) {s t : List Q} {u u' : List Bool}
    (h : Path T s u u' t) : Tile δ .R t u.reverse s u'.reverse := by
  induction h with
  | nil s => exact Tile.nil s .R
  | @cons s t r a b u u' hm _ ih =>
    have := List.all_eq_true.mp hT _ hm
    have hc : Tile δ .R t [a] s [b] := check_sound _ _ _ _ _ _ (by simpa using this)
    simpa using ih.appendR hc

/-- Every turn tile of sweeps that arrive rightwards: on the turning cell holding `a`, the left boundary is crossed
by the arriving sweep's sequence and then the leaving sweep's, the right boundary never. -/
def checkTurnR (δ : Q → Bool → Option (Bool × Dir × Q)) (T : List (Trans Q)) : Bool :=
  T.all fun t => check δ (t.1.length + t.2.2.2.length + 1) .L (t.1 ++ t.2.2.2) t.2.1 [] == some t.2.2.1

/-- Every turn tile of sweeps that arrive leftwards (the mirror). -/
def checkTurnL (δ : Q → Bool → Option (Bool × Dir × Q)) (T : List (Trans Q)) : Bool :=
  T.all fun t => check δ (t.1.length + t.2.2.2.length + 1) .R [] t.2.1 (t.1 ++ t.2.2.2) == some t.2.2.1

/-- An excursion to the right: a rightward sweep over `u` (a path of `TR` from `s` to `t`), a turn on the next cell
`a` (a turn tile `(t, a, b, t')`), and the leftward sweep back over what the first sweep wrote (a path of `TL` from
`t'` to `s'`, writing `v` right to left).  The head never passes the turning cell, and the left boundary of `u` is
crossed by `s` and then `s'`.  An odd `s` says the first sweep ends on the far side, as every sweep does. -/
theorem excursionR {TR TL C : List (Trans Q)} (hR : checkAllR δ TR = true) (hL : checkAllL δ TL = true)
    (hC : checkTurnR δ C = true) {s t t' s' : List Q} {u u₁ v : List Bool} {a b : Bool}
    (hs : s.length % 2 = 1) (p₁ : Path TR s u u₁ t) (hm : (t, a, b, t') ∈ C) (p₂ : Path TL t' u₁.reverse v s') :
    Tile δ .L (s ++ s') (u ++ [a]) [] (v.reverse ++ [b]) := by
  have h₁ := path_tileR hR p₁
  have h₂ : Tile δ .R s' u₁ t' v.reverse := by simpa using path_tileL hL p₂
  have h₃ : Tile δ .L (s ++ s') u (t ++ t') v.reverse :=
    h₁.seq (by simpa [fin, hs, Side.flip] using h₂)
  have hc := List.all_eq_true.mp hC _ hm
  have h₄ : Tile δ .L (t ++ t') [a] [] [b] := check_sound _ _ _ _ _ _ (by simpa using hc)
  exact h₃.append h₄

/-- An excursion to the left: a leftward sweep over `u` (tape order; a path of `TL` from `s` to `t` reading
`u.reverse`), a turn on the cell `a` to its left, and the rightward sweep back.  An odd `t` says the first sweep ends on the far side. -/
theorem excursionL {TR TL C : List (Trans Q)} (hR : checkAllR δ TR = true) (hL : checkAllL δ TL = true)
    (hC : checkTurnL δ C = true) {s t t' s' : List Q} {u u₁ v : List Bool} {a b : Bool}
    (ht : t.length % 2 = 1) (p₁ : Path TL s u.reverse u₁ t) (hm : (t, a, b, t') ∈ C)
    (p₂ : Path TR t' u₁.reverse v s') :
    Tile δ .R [] ([a] ++ u) (s ++ s') ([b] ++ v) := by
  have h₁ : Tile δ .R t u s u₁.reverse := by simpa using path_tileL hL p₁
  have h₂ := path_tileR hR p₂
  have h₃ : Tile δ .R (t ++ t') u (s ++ s') v :=
    h₁.seq (by simpa [fin, ht, Side.flip] using h₂)
  have hc := List.all_eq_true.mp hC _ hm
  have h₄ : Tile δ .R [] [a] (t ++ t') [b] := check_sound _ _ _ _ _ _ (by simpa using hc)
  exact h₄.appendR h₃

/-- Chain the given transitions of `T` from state `s`: the word read, the word written and the last state
(`none` if one of them is not in `T` or does not start where the one before ends). -/
def trace (T : List (Trans Q)) (s : List Q) : List (Trans Q) → Option (List Bool × List Bool × List Q)
  | [] => some ([], [], s)
  | t :: ts =>
    if T.contains t && t.1 == s then
      match trace T t.2.2.2 ts with
      | none => none
      | some (u, u', r) => some (t.2.1 :: u, t.2.2.1 :: u', r)
    else none

theorem trace_path {T : List (Trans Q)} : ∀ {ts : List (Trans Q)} {s : List Q} {u u' : List Bool} {r : List Q},
    trace T s ts = some (u, u', r) → Path T s u u' r
  | [], s, u, u', r, h => by
    simp [trace] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .nil s
  | t :: ts, s, u, u', r, h => by
    simp only [trace] at h
    cases hc : (T.contains t && t.1 == s) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      cases hg : trace T t.2.2.2 ts with
      | none => rw [hg] at h; cases h
      | some x =>
        obtain ⟨v, v', r'⟩ := x
        simp only [hg, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hc
        obtain ⟨hm, rfl⟩ := hc
        exact .cons hm (trace_path hg)

end

/-! ## Crossing sequences of length one: ordinary runs and block rewrites -/

/-- A rightward tile with one crossing on each side is one run across the word. -/
theorem Tile.run {p q : Q} {u u' : List Bool} (h : Tile δ .L [p] u [q] u') : Run δ .L p u .R q u' := by
  cases h with
  | LR hr ht => cases ht; exact hr

/-- A leftward tile with one crossing on each side is one run across the word. -/
theorem Tile.runL {p q : Q} {u u' : List Bool} (h : Tile δ .R [q] u [p] u') : Run δ .R p u .L q u' := by
  cases h with
  | RL hr ht => cases ht; exact hr

/-- A rightward run across `u` that keeps its state crosses `u^k`: `L p> u^k R` becomes `L u'^k p> R`. -/
theorem Run.cross {p : Q} {u u' : List Bool} (h : Run δ .L p u .R p u') (k : Nat) :
    Go δ (fun L R => ⟨L, rep k u R, p⟩) (fun L R => ⟨rep k u'.reverse L, R, p⟩) := by
  induction k with
  | zero => exact Go.refl δ _
  | succ k ih =>
    have h₁ : Go δ (fun L R => (⟨L, rep (k + 1) u R, p⟩ : Cfg Q)) (fun L R => ⟨app u'.reverse L, rep k u R, p⟩) :=
      h.ctx id (rep k u)
    have h₂ := ih.ctx (app u'.reverse) id
    have e : (fun L R => (⟨rep k u'.reverse (app u'.reverse L), id R, p⟩ : Cfg Q)) =
        fun L R => ⟨rep (k + 1) u'.reverse L, R, p⟩ := by
      funext L R; rw [rep_app_comm]; rfl
    rw [e] at h₂
    exact h₁.trans h₂

/-- A leftward run across `u` that keeps its state crosses `u^k`: the head starts on the last cell of `u^k`
(`lcfg`: the first cell of the left stream) and ends on the cell before it, leaving `u'^k`. -/
theorem Run.crossL {p : Q} {u u' : List Bool} (h : Run δ .R p u .L p u') (k : Nat) :
    Go δ (fun L R => lcfg (rep k u.reverse L) R p) (fun L R => lcfg L (rep k u' R) p) := by
  induction k with
  | zero => exact Go.refl δ _
  | succ k ih =>
    have h₁ : Go δ (fun L R => lcfg (rep (k + 1) u.reverse L) R p)
        (fun L R => lcfg (rep k u.reverse L) (app u' R) p) := h.ctx (rep k u.reverse) id
    have h₂ := ih.ctx id (app u')
    have e : (fun L R => lcfg (id L) (rep k u' (app u' R)) p) = fun L R => lcfg L (rep (k + 1) u' R) p := by
      funext L R; rw [rep_app_comm]; rfl
    rw [e] at h₂
    exact h₁.trans h₂

end

end TM.Tiling
