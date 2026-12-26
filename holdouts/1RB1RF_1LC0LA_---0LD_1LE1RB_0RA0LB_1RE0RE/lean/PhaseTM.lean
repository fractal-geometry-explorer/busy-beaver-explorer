import Machine
import PhaseTok
/-! The token rules of `PhaseTok.lean` are runs of the machine (the rules are DeepMind's; proved here again on this
library's definitions). A token is a run of 0s and a 1; mode R is state F with the head on the first cell to the right, modes A
and B are states A and B with the head on the first cell to the left. -/
namespace Phase
open TM T Md
def wd : T → List Bool
  | z => [true] | o => [false, true] | t => [false, false, true] | h => [false, false, false, true] | f => [false, false, false, false, true]
def enc : W → Tape | [] => blank | x :: w => app (wd x) (enc w)
def sem : C → H12189.Config
  | ⟨R, l, r⟩ => ⟨enc l, enc r, .F⟩
  | ⟨A, l, r⟩ => ⟨tail (enc l), cons (enc l 0) (enc r), .A⟩
  | ⟨B, l, r⟩ => ⟨tail (enc l), cons (enc l 0) (enc r), .B⟩
def Run (c d : H12189.Config) : Prop := ∃ n, H12189.steps n c = some d
macro "ex" : tactic => `(tactic| first | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩ | exact ⟨12, rfl⟩ | exact ⟨0, rfl⟩)
theorem halts (l r) : ∃ n c, H12189.steps n (sem ⟨B, t :: l, r⟩) = some c ∧ H12189.step c = none := by
  first | exact ⟨1, _, rfl, rfl⟩ | exact ⟨2, _, rfl, rfl⟩ | exact ⟨3, _, rfl, rfl⟩
theorem blank0 : blank 0 = false := rfl
/-- the same, where a 0 at the end of the tape has to be read as blank tape -/
macro "exb" : tactic => `(tactic| first | (refine ⟨1, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨2, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨3, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨4, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨5, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨6, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨7, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨8, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨9, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨10, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨11, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨12, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨13, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨14, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨15, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done) | (refine ⟨16, ?_⟩; simp [TM.steps, TM.step, TM.blankCfg, H12189.trans, sem, enc, wd, cons_false_blank, tail_blank, blank0]; done))
theorem start : Run H12189.init (sem ⟨R, [z], [o]⟩) := by exb
theorem Run.trans {a b c} (h : Run a b) (g : Run b c) : Run a c := by
  obtain ⟨m, h⟩ := h; obtain ⟨n, g⟩ := g; exact ⟨m+n, steps_seq _ h g⟩
macro "fin" h:ident : tactic => `(tactic| first | (cases $h:ident; done) | (cases $h:ident; ex) | (cases $h:ident; exb))
set_option maxHeartbeats 4000000 in
/-- every token rule is a run of the machine -/
theorem sound {c d : C} (h : step c = some d) : Run (sem c) (sem d) := by
  obtain ⟨m, l, r⟩ := c
  cases m with
  | R =>
    rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨w, r⟩⟩⟩
    · cases h; ex
    · cases x <;> rcases l with _ | ⟨q, l⟩ <;> (try cases q) <;> fin h
    · cases x <;> cases y <;> rcases l with _ | ⟨q, l⟩ <;> (try cases q) <;> fin h
    · cases x <;> cases y <;> rcases l with _ | ⟨q, l⟩ <;> (try cases q) <;> first | (fin h) | (cases w <;> fin h)
  | A =>
    rcases l with _ | ⟨q, _ | ⟨q', _ | ⟨q'', l⟩⟩⟩ <;> rcases r with _ | ⟨x, r⟩ <;>
      (try cases q) <;> (try cases x) <;> first | (fin h) | (cases q' <;> first | (fin h) | (cases q'' <;> fin h))
  | B =>
    rcases l with _ | ⟨q, _ | ⟨q', _ | ⟨q'', l⟩⟩⟩ <;> rcases r with _ | ⟨x, r⟩ <;>
      (try cases q) <;> (try cases x) <;> first | (fin h) | (cases q' <;> first | (fin h) | (cases q'' <;> fin h))
/-- so every statement of `PhaseTok.lean` about token rules is one about the machine -/
theorem To.run {c d : C} (h : To c d) : Run (sem c) (sem d) := by
  obtain ⟨n, h⟩ := h
  induction n generalizing c with
  | zero => cases h; exact ⟨0, rfl⟩
  | succ n ih =>
    simp only [it] at h
    cases e : step c with
    | none => rw [e] at h; cases h
    | some x => rw [e] at h; exact (sound e).trans (ih h)
end Phase
#print axioms Phase.To.run
#print axioms Phase.sound
#print axioms Phase.start
