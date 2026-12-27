import Machine

/-!
# 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC: a stream that is eaten, and the machine halts

The head turns with the left side `left` (the 419 cells left of the turning point of the real run at step 1,014,413,205,
and anything beyond) and the right side `win` (the 59 cells of the real window there) and `stream` (241 cells of another
stream, in which every 20 neighbouring cells also occur in the real stream), then blank tape. After 411,815 steps the
machine halts. So a proof that the machine never halts cannot allow every stream that looks like the real one in short
pieces: with the real left side, streams of this kind can be used up.
-/

namespace H106785

open TM

/-- One step on lists: `l` is the known part of the left side, `none` when the head would leave it or the machine halts. -/
def wstep (c : FCfg St) : Option (FCfg St) :=
  match trans c.st (c.r.headD false), c.l with
  | none, _ => none
  | some (w, .R, s), l => some ⟨w :: l, c.r.tail, s⟩
  | some (_, .L, _), [] => none
  | some (w, .L, s), b :: l => some ⟨l, b :: w :: c.r.tail, s⟩

/-- `n` steps of `wstep`. -/
def wsteps : Nat → FCfg St → Option (FCfg St)
  | 0, c => some c
  | n + 1, c => match wstep c with
    | none => none
    | some d => wsteps n d

/-- The configuration of `c` with the tape `X` beyond the known left part. -/
def put (X : Tape) (c : FCfg St) : Config := ⟨app c.l X, app c.r blank, c.st⟩

theorem wstep_ok (X : Tape) (c d : FCfg St) (h : wstep c = some d) : step (put X c) = some (put X d) := by
  obtain ⟨l, r, s⟩ := c
  unfold wstep at h
  simp only at h
  unfold step TM.step put
  simp only [app_head]
  split at h
  · cases h
  · rename_i hw; cases h; simp only [hw, app_tail]; rfl
  · cases h
  · rename_i hw; cases h; simp only [hw, app_tail]; rfl

theorem wsteps_ok (X : Tape) (n : Nat) (c d : FCfg St) (h : wsteps n c = some d) :
    steps n (put X c) = some (put X d) := by
  induction n generalizing c with
  | zero => cases h; rfl
  | succ n ih =>
    unfold wsteps at h
    split at h
    · cases h
    · rename_i e he
      show steps (n + 1) (put X c) = _
      unfold steps TM.steps
      rw [show TM.step trans (put X c) = some (put X e) from wstep_ok X c e he]
      exact ih e h

/-- Cells written as a string. -/
def cells (s : String) : List Bool := s.toList.map (· == '1')

/-- The 419 cells left of the turning point, as they lie on the tape. -/
def left : String :=
  "0011111010111010100110011010001101010111010001101001111101010111101000110011101010101010011110111010" ++
  "1000110101111110100011010011011011111010001111101010011011011011011111010111111010011011011001011101" ++
  "0001101001111101010101001100110111010101110101000110100111001110101000110011111010001101111010111010" ++
  "1000110001111101001100110100110110010111010101110100110110111110100110011000110101001111100111010101" ++
  "1101010101010100011"

/-- The real window, 59 cells from the head on. -/
def win : String := "00111110111011101011011111110111101111111101110111111011101"

/-- The stream after it, 241 cells. -/
def stream : String :=
  "1110101111011110111101101011101011101011101011010110101101011110110101111011010111010111010111101101" ++
  "0110101111011110111101101011101011110111010111101110101110101110101101011101011010111101110101110101" ++
  "10101111011101011101011110111010111010111"

/-- The head at the turning point. -/
def start : FCfg St := ⟨(cells left).reverse, cells win ++ cells stream, .A⟩

/-- 411,815 steps later the head is in state F on a 0. By compiled evaluation (`native_decide`). -/
theorem run_end : ((wsteps 411815 start).map fun d => (d.st == .F && d.r.headD false == false)) = some true := by
  native_decide

/-- Whatever lies further left, the machine halts from there. -/
theorem halts_eaten (X : Tape) : Halts trans (put X start) := by
  have h := run_end
  cases e : wsteps 411815 start with
  | none => rw [e] at h; cases h
  | some d =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨411815, put X d, wsteps_ok X _ _ _ e, ?_⟩
    obtain ⟨l, r, s⟩ := d
    obtain ⟨h1, h2⟩ := h
    simp only at h1 h2
    subst h1
    unfold TM.step put
    simp only [app_head, h2]
    rfl

end H106785
