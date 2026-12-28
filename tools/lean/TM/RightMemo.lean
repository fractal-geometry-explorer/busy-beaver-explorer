import TM.Insert

/-!
# A checked simulator that remembers what whole right parts of the tape do

For machines whose trips to the right cross a long stretch of tape and leave it as it was, only moved by `K` cells.
Such a trip costs one lookup here, so a run of `t` trips costs about `t` times the short part that really changes,
not `t` times the width of the tape.

The tape right of the head is a list of cells (`R`), and any suffix of it may carry a note `ann p q w n`: a head that
enters this suffix from the left in state `p` leaves it to the left in state `q` after `n` steps, for any tape on
the left, and the suffix is then the same with the word `w` in front (`R.Ok`).  A note is written when the run has
just seen such a visit: every cell left of the head keeps the state and the right part of the tape with which the
head last entered it, so when the head comes back over it, the visit is over and its result can be compared.
The comparison stops at the first cell that differs and at shared memory, which is where the notes are.

`run_ok`: `reach δ q K f` is a number of steps the machine makes from blank tape in state `q` (`f` is the number of
moves of the simulator).  `Mirror`: the same for the machine with left and right exchanged.  The idea was tried first in
`tools/c/rightmemo.cpp`.
-/

namespace TM
namespace RightMemo

variable {Q : Type}

/-- The tape right of the head: cells, and notes on suffixes. -/
inductive R (Q : Type)
  | nil
  | cell (c : Bool) (t : R Q)
  | ann (p q : Q) (w : List Bool) (n : Nat) (t : R Q)

namespace R

/-- The cells as a tape. -/
def val : R Q → Tape
  | nil => blank
  | cell c t => cons c t.val
  | ann _ _ _ _ t => t.val

/-- The cells as a list. -/
def list : R Q → List Bool
  | nil => []
  | cell c t => c :: t.list
  | ann _ _ _ _ t => t.list

theorem val_eq : ∀ t : R Q, t.val = app t.list blank
  | nil => rfl
  | cell c t => by simp [val, list, val_eq t]
  | ann _ _ _ _ t => by simp [val, list, val_eq t]

/-- Put a cell in front; blank tape stays `nil`. -/
def push (c : Bool) (t : R Q) : R Q :=
  match c, t with
  | false, nil => nil
  | c, t => cell c t

theorem val_push (c : Bool) (t : R Q) : (push c t).val = cons c t.val := by
  unfold push
  split
  · exact cons_false_blank.symm
  · rfl

def pushes : List Bool → R Q → R Q
  | [], t => t
  | c :: w, t => push c (pushes w t)

theorem val_pushes : ∀ (w : List Bool) (t : R Q), (pushes w t).val = app w t.val
  | [], _ => rfl
  | c :: w, t => by rw [pushes, val_push, val_pushes w t]; rfl

/-- The first cell and the rest. -/
def pop : R Q → Bool × R Q
  | nil => (false, nil)
  | cell c t => (c, t)
  | ann _ _ _ _ t => t.pop

theorem val_pop : ∀ t : R Q, t.val = cons t.pop.1 t.pop.2.val
  | nil => cons_false_blank.symm
  | cell _ _ => rfl
  | ann _ _ _ _ t => val_pop t

/-- The first `k` cells and the rest. -/
def take : Nat → R Q → List Bool × R Q
  | 0, t => ([], t)
  | k + 1, t => let a := t.pop; let b := take k a.2; (a.1 :: b.1, b.2)

theorem val_take : ∀ (k : Nat) (t : R Q), t.val = app (take k t).1 (take k t).2.val
  | 0, _ => rfl
  | k + 1, t => by rw [val_pop t, val_take k t.pop.2]; rfl

/-- The rest alone. -/
def drop : Nat → R Q → R Q
  | 0, t => t
  | k + 1, t => drop k t.pop.2

theorem drop_eq : ∀ (k : Nat) (t : R Q), drop k t = (take k t).2
  | 0, _ => rfl
  | k + 1, t => drop_eq k t.pop.2

/-- The same cells?  Shared memory is not read. -/
def same (a b : R Q) : { x : Bool // x = true ↔ a.list = b.list } :=
  let body : Unit → { x : Bool // x = true ↔ a.list = b.list } := fun _ =>
    match a, b with
    | ann _ _ _ _ t, b => same t b
    | nil, ann _ _ _ _ t => same nil t
    | cell c s, ann _ _ _ _ t => same (cell c s) t
    | nil, nil => ⟨true, by simp⟩
    | nil, cell .. => ⟨false, by simp [list]⟩
    | cell .., nil => ⟨false, by simp [list]⟩
    | cell c s, cell d t =>
      if h : c = d then ⟨(same s t).1, by rw [(same s t).2]; simp [list, h]⟩ else ⟨false, by simp [list, h]⟩
  ⟨withPtrEq a b (fun _ => (body ()).1) (fun h => (body ()).2.mpr (by rw [h])), (body ()).2⟩

/-- A note that fits the state `p`. -/
def find [DecidableEq Q] (p : Q) : R Q → Option (Q × List Bool × Nat)
  | ann p' q w n t => if p' = p then some (q, w, n) else find p t
  | _ => none

variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- For every tape on the left: entered from the left in state `p`, the tape `r` is left to the left after `n` steps in
state `q`, and is `r'` then. -/
def Visit (p : Q) (r : Tape) (n : Nat) (q : Q) (r' : Tape) : Prop :=
  ∀ L : Tape, steps δ n ⟨L, r, p⟩ = some ⟨tail L, cons (L 0) r', q⟩

/-- All notes are true. -/
def Ok : R Q → Prop
  | nil => True
  | cell _ t => t.Ok
  | ann p q w n t => t.Ok ∧ Visit δ p t.val n q (app w t.val)

theorem ok_push {c : Bool} {t : R Q} (h : t.Ok δ) : (push c t).Ok δ := by
  unfold push; split <;> exact h

theorem ok_pushes {t : R Q} (h : t.Ok δ) : ∀ w : List Bool, (pushes w t).Ok δ
  | [] => h
  | _ :: w => ok_push δ (ok_pushes h w)

theorem ok_pop : ∀ {t : R Q}, t.Ok δ → t.pop.2.Ok δ
  | nil, _ => trivial
  | cell _ _, h => h
  | ann _ _ _ _ t, h => ok_pop (t := t) h.1

theorem ok_take : ∀ (k : Nat) {t : R Q}, t.Ok δ → (take k t).2.Ok δ
  | 0, _, h => h
  | k + 1, _, h => ok_take k (ok_pop δ h)

theorem find_ok [DecidableEq Q] {p q : Q} {w : List Bool} {n : Nat} :
    ∀ {t : R Q}, t.Ok δ → t.find p = some (q, w, n) → Visit δ p t.val n q (app w t.val)
  | nil, _, h => by simp [find] at h
  | cell _ _, _, h => by simp [find] at h
  | ann p' q' w' n' t, o, h => by
    unfold find at h
    split at h
    · rename_i e; cases h; cases e; exact o.2
    · exact find_ok (t := t) o.1 h

/-- After a visit of `n` steps that turned `r` into `s`: `s`, with a note if it is `r` behind `K` new cells. -/
def note (K : Nat) (p q : Q) (n : Nat) (r s : R Q) : R Q :=
  if (same (drop K s) r).1 then let a := take K s; pushes a.1 (ann p q a.1 n a.2) else s

theorem note_ok (K : Nat) {p q : Q} {n : Nat} {r s : R Q} (o : s.Ok δ) (v : Visit δ p r.val n q s.val) :
    (note K p q n r s).val = s.val ∧ (note K p q n r s).Ok δ := by
  unfold note
  rw [drop_eq]
  split
  · rename_i h
    have e : (take K s).2.val = r.val := by rw [val_eq, val_eq, (same _ r).2.mp h]
    have v' : Visit δ p (take K s).2.val n q (app (take K s).1 (take K s).2.val) := by rwa [← val_take K s, e]
    exact ⟨by rw [val_pushes]; exact (val_take K s).symm,
      ok_pushes δ (t := ann p q _ n (take K s).2) ⟨ok_take δ K o, v'⟩ _⟩
  · exact ⟨rfl, o⟩

end R

variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- A cell `c` left of the head.  The head last entered it from the left in state `p`, the tape from there on being
`r`, and left it to the right after `d` steps. -/
structure Frame (Q : Type) where
  p : Q
  r : R Q
  d : Nat
  c : Bool

/-- The steps recorded in the cells left of the head. -/
def total : List (Frame Q) → Nat → Nat
  | [], n => n
  | f :: fs, n => total fs (n + f.d)

/-- The run: `f` moves.  The cell under the head is `c`, `r` is the tape right of it; the head entered the cell from the left in
state `p` on the tape `e`, `d` steps ago; `N` steps were made before the head entered the leftmost cell. -/
@[specialize δ] def go [DecidableEq Q] (K : Nat) : Nat → Nat → List (Frame Q) → Q → R Q → Nat → Q → Bool → R Q → Nat
  | 0, N, fs, _, _, d, _, _, _ => total fs (N + d)
  | f + 1, N, fs, p, e, d, s, c, r =>
    match δ s c with
    | none => total fs (N + d)
    | some (b, .R, s') =>
      match r.find s' with
      | some (q, w, n) => go K f N fs p e (d + 1 + n) q b (r.pushes w)
      | none => let a := r.pop; go K f N (⟨p, e, d + 1, b⟩ :: fs) s' r 0 s' a.1 a.2
    | some (b, .L, s') =>
      let r' := R.note K p s' (d + 1) e (r.push b)
      match fs with
      | [] => go K f (N + (d + 1)) [] s' (r'.push false) 0 s' false r'
      | g :: fs => go K f N fs g.p g.r (g.d + (d + 1)) s' g.c r'

/-- What the cells left of the head say about the run so far: it entered the present cell in state `p`, the tape from there on
being `e`. -/
def Chain (q0 : Q) (N : Nat) : List (Frame Q) → Q → Tape → Prop
  | [], p, e => steps δ N (blankCfg q0) = some ⟨blank, e, p⟩
  | f :: fs, p, e => f.r.Ok δ ∧ (∀ L : Tape, steps δ f.d ⟨L, f.r.val, f.p⟩ = some ⟨cons f.c L, e, p⟩) ∧
      Chain q0 N fs f.p f.r.val

variable {δ}

theorem total_ok {q0 : Q} {N : Nat} : ∀ {fs : List (Frame Q)} {p : Q} {e : Tape} {d : Nat}, Chain δ q0 N fs p e →
    (∀ L : Tape, ∃ c, steps δ d ⟨L, e, p⟩ = some c) → ∃ c, steps δ (total fs (N + d)) (blankCfg q0) = some c
  | [], _, _, _, h, v => (v blank).imp fun _ => steps_seq δ h
  | f :: fs, _, _, d, h, v => by
    have := total_ok (d := f.d + d) h.2.2 fun L => (v (cons f.c L)).imp fun _ => steps_seq δ (h.2.1 L)
    rwa [show N + (f.d + d) = N + d + f.d by omega] at this

theorem go_ok [DecidableEq Q] (K : Nat) (q0 : Q) : ∀ (f N : Nat) (fs : List (Frame Q)) (p : Q) (e : R Q) (d : Nat) (s : Q) (c : Bool)
    (r : R Q), Chain δ q0 N fs p e.val → e.Ok δ → r.Ok δ →
    (∀ L : Tape, steps δ d ⟨L, e.val, p⟩ = some ⟨L, cons c r.val, s⟩) →
    ∃ x, steps δ (go δ K f N fs p e d s c r) (blankCfg q0) = some x
  | 0, N, fs, p, e, d, s, c, r, h, _, _, v => total_ok h fun L => ⟨_, v L⟩
  | f + 1, N, fs, p, e, d, s, c, r, h, oe, o, v => by
    unfold go
    split
    · exact total_ok h fun L => ⟨_, v L⟩
    · rename_i b s' hd
      have v1 : ∀ L : Tape, steps δ (d + 1) ⟨L, e.val, p⟩ = some ⟨cons b L, r.val, s'⟩ := fun L =>
        steps_seq δ (v L) (steps_succ_of_step δ 0 (by simp [step, hd]))
      split
      · rename_i q w n hf
        refine go_ok K q0 f _ _ _ _ _ _ _ _ h oe (R.ok_pushes δ o w) fun L => ?_
        rw [R.val_pushes]
        exact steps_seq δ (v1 L) (R.find_ok δ o hf (cons b L))
      · refine go_ok K q0 f _ _ _ _ _ _ _ _ ⟨oe, v1, h⟩ o (R.ok_pop δ o) fun L => ?_
        rw [← R.val_pop]; rfl
    · rename_i b s' hd
      have v1 : R.Visit δ p e.val (d + 1) s' (r.push b).val := fun L => by
        rw [R.val_push]
        exact steps_seq δ (v L) (steps_succ_of_step δ 0 (by simp [step, hd]))
      obtain ⟨n1, n2⟩ := R.note_ok δ K (R.ok_push δ o) v1
      rw [← n1] at v1
      split
      · refine go_ok K q0 f _ _ _ _ _ _ _ _ ?_ (R.ok_push δ n2) n2 fun L => by rw [R.val_push]; rfl
        rw [R.val_push]
        exact steps_seq δ h (v1 blank)
      · rename_i g fs
        refine go_ok K q0 f _ _ _ _ _ _ _ _ h.2.2 h.1 n2 fun L => ?_
        exact steps_seq δ (h.2.1 L) (v1 (cons g.c L))

/-- The number of steps the run of `f` moves makes from blank tape in state `q`. -/
@[specialize δ] def reach [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (q : Q) (K f : Nat) : Nat :=
  go δ K f 0 [] q .nil 0 q false .nil

/-- **Bounded run.** -/
theorem run_ok [DecidableEq Q] (q : Q) (K f N : Nat) (h : N ≤ reach δ q K f) : ∃ c, steps δ N (blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := go_ok (δ := δ) K q f 0 [] q .nil 0 q false .nil rfl trivial trivial fun L => by
    rw [R.val, cons_false_blank]; rfl
  exact steps_le δ (b := reach δ q K f - N) (by rw [Nat.add_sub_cancel' h]; exact hc)

/-! ## Left and right exchanged -/

/-- The mirrored table. -/
def mir (δ : Q → Bool → Option (Bool × Dir × Q)) (q : Q) (b : Bool) : Option (Bool × Dir × Q) :=
  (δ q b).map fun x => (x.1, x.2.1.flip, x.2.2)

theorem steps_mir [DecidableEq Q] : ∀ (n : Nat) {c c' : Cfg Q}, steps (mir δ) n c = some c' →
    steps δ n (mirrorCfg id c) = some (mirrorCfg id c')
  | 0, c, c', h => by cases h; rfl
  | n + 1, c, c', h => by
    have m := step_mirrorCfg (mir δ) δ id (fun q b => by
      rcases e : δ q b with _ | ⟨w, d, s⟩ <;> simp [mir, e]; cases d <;> rfl) c
    unfold steps at h ⊢
    split at h
    · cases h
    · rename_i d hd
      rw [m, hd]; exact steps_mir n h

/-- **Bounded run** of the mirrored machine, for the machine itself. -/
theorem run_ok_mir [DecidableEq Q] (q : Q) (K f N : Nat) (h : N ≤ reach (mir δ) q K f) :
    ∃ c, steps δ N (blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := run_ok (δ := mir δ) q K f N h
  exact ⟨_, mirrorCfg_blank id q ▸ steps_mir N hc⟩

end RightMemo
end TM
