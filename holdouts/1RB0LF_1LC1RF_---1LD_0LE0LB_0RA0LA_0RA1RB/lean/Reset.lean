import Round
import Bounce

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: resets that need one phase

A reset starts at a left-end visit of D whose digit list ends in 1:  `[1, b₁+2, …, bₙ+2, b+2, 1]`.

* `reset_start`: the head sweeps right (as in a round trip, `Round.lean`), meets the final 1 and starts a cursor in
  the last digit b+2; before the first z (`bounce_prex`, `bounce_prez`) it eats that digit and sets the counter to
  2(b+2) - 1.  The tape left of the cursor is then the words  z  (z x^bᵢ)ᵢ  (the leading 1 reads as a bare z).
* `eat_all`: each bounce eats the word left of the cursor (`Bounce.lean`): an x adds 3 to the partial, a z emits the
  digit partial + 5 and sets the partial to -1; the counter loses 1 per bounce.
* `reset_end`: once the leading z is eaten, D sweeps to the left end and the tape is the digit list
  `[1] ++ emitted digits ++ [counter + 1]`.

`reset_one_phase` puts these together: when the counter 2(b+2) - 1 covers every word, the reset is the map of
`py/reset_sim.py` with a single phase.  Resets in which the counter runs out (parks) are not covered here.
-/

namespace H140963

open TM

/-- A word on the left tape: z (`true`) or x (`false`). -/
def push : Bool → Tape → Tape
  | true, T => zL T
  | false, T => app xr T

/-- Words on the left tape, listed from the head outwards (rightmost word first). -/
def wordsR : List Bool → Tape → Tape
  | [], T => T
  | w :: ws, T => push w (wordsR ws T)

theorem wordsR_append : ∀ (l₁ l₂ : List Bool) (T : Tape), wordsR (l₁ ++ l₂) T = wordsR l₁ (wordsR l₂ T)
  | [], _, _ => rfl
  | w :: ws, l₂, T => by simp only [List.cons_append, wordsR, wordsR_append ws l₂ T]

theorem wordsR_xs : ∀ (b : Nat) (T : Tape), wordsR (List.replicate b false) T = rep b xr T
  | 0, _ => rfl
  | b + 1, T => by
    show app xr (wordsR (List.replicate b false) T) = app xr (rep b xr T)
    rw [wordsR_xs b T]

/-- The words of `z x^b₁ z x^b₂ …` (as pushed by `pushZX`), rightmost first. -/
def toksOf : List Nat → List Bool
  | [] => []
  | b :: bs => toksOf bs ++ (List.replicate b false ++ [true])

theorem pushZX_toks : ∀ (bs : List Nat) (T : Tape), pushZX bs T = wordsR (toksOf bs) T
  | [], _ => rfl
  | b :: bs, T => by
    simp only [pushZX, toksOf, wordsR_append, wordsR_xs, pushZX_toks bs]
    rfl

/-- The state of the cursor: partial -1 or partial p, and the digits emitted (as x counts, digit = count + 2). -/
inductive Part where
  | neg
  | pos (p : Nat)

def cfgS : Part → List Nat → Nat → Tape → Config
  | .neg, as, C, T => negCfg as C T
  | .pos p, as, C, T => posCfg p as C T

/-- One word eaten: x adds 3 to the partial (-1 + 3 = 2), z emits partial + 5 and resets the partial to -1. -/
def eatTok : Part × List Nat → Bool → Part × List Nat
  | (.pos p, as), false => (.pos (p + 3), as)
  | (.pos p, as), true => (.neg, (p + 3) :: as)
  | (.neg, as), false => (.pos 2, as)
  | (.neg, as), true => (.neg, 2 :: as)

def eatAll : Part × List Nat → List Bool → Part × List Nat
  | s, [] => s
  | s, w :: ws => eatAll (eatTok s w) ws

theorem eat_one (s : Part × List Nat) (w : Bool) (C : Nat) (L : Tape) :
    Reach (cfgS s.1 s.2 (C + 1) (dng (push w L))) (cfgS (eatTok s w).1 (eatTok s w).2 C (dng L)) := by
  obtain ⟨q, as⟩ := s
  cases q with
  | neg => cases w with
    | false => exact bounce_mx as C L
    | true => exact bounce_mz as C L
  | pos p => cases w with
    | false => exact bounce_px p as C L
    | true => exact bounce_pz p as C L

/-- Eating a list of words, one bounce each, while the counter lasts. -/
theorem eat_all : ∀ (ws : List Bool) (s : Part × List Nat) (C : Nat) (T : Tape),
    Reach (cfgS s.1 s.2 (C + ws.length) (dng (wordsR ws T))) (cfgS (eatAll s ws).1 (eatAll s ws).2 C (dng T))
  | [], _, _, _ => ⟨0, rfl⟩
  | w :: ws, s, C, T => by
    have h1 := eat_one s w (C + ws.length) (wordsR ws T)
    have h2 := eat_all ws (eatTok s w) C T
    rw [show C + (w :: ws).length = C + ws.length + 1 by simp [List.length_cons]; omega]
    exact h1.trans h2

theorem eatAll_append (s : Part × List Nat) : ∀ (l₁ l₂ : List Bool), eatAll s (l₁ ++ l₂) = eatAll (eatAll s l₁) l₂ := by
  intro l₁; induction l₁ generalizing s with
  | nil => intro _; rfl
  | cons w ws ih => intro l₂; exact ih (eatTok s w) l₂

theorem eatAll_last_z (s : Part × List Nat) (ws : List Bool) : (eatAll s (ws ++ [true])).1 = .neg := by
  rw [eatAll_append]
  obtain ⟨q, as⟩ := eatAll s ws
  cases q <;> rfl

/-! ## The start of a reset -/

theorem eL_top (b : Nat) (X : Tape) : ∃ Y, eL b X = cons true Y := by
  cases b with
  | zero => exact ⟨_, rfl⟩
  | succ k => exact ⟨_, rfl⟩

theorem cons_eL (b : Nat) (X : Tape) : cons true (eL b X) = rep b xr (zL (cons true X)) := by
  unfold eL; rw [rot101]; rfl

theorem pushAll_zx : ∀ (bs : List Nat) (L : Tape), cons true (pushAll bs L) = pushZX bs (cons true L)
  | [], _ => rfl
  | b :: bs, L => by
    show cons true (pushAll bs (eL b L)) = pushZX bs (rep b xr (zL (cons true L)))
    rw [pushAll_zx bs (eL b L), cons_eL]

theorem pushAll_snoc (c : Nat) : ∀ (bs : List Nat) (L : Tape), pushAll (bs ++ [c]) L = eL c (pushAll bs L)
  | [], _ => rfl
  | b :: bs, L => pushAll_snoc c bs (eL b L)

theorem pushZX_snoc (c : Nat) : ∀ (bs : List Nat) (T : Tape), pushZX (bs ++ [c]) T = rep c xr (zL (pushZX bs T))
  | [], _ => rfl
  | b :: bs, T => pushZX_snoc c bs (rep b xr (zL T))

theorem pre_xs : ∀ (b m : Nat) (T : Tape), Reach (preCfg m (dng (rep b xr T))) (preCfg (m + 2 * b) (dng T))
  | 0, _, _ => ⟨0, rfl⟩
  | b + 1, m, T => by
    have h1 := bounce_prex m (rep b xr T)
    have h2 := pre_xs b (m + 2) T
    rw [show m + 2 * (b + 1) = m + 2 + 2 * b by omega]
    exact h1.trans h2

/-- **Start of a reset.**  From the visit `[1, b₁+2, …, bₙ+2, b+2, 1]` the cursor has eaten the digit b+2, the
partial is -1, nothing is emitted, and the counter is 2(b+2) - 1; left of the cursor are the words of the other
digits, the leading 1 as a bare z. -/
theorem reset_start (bs : List Nat) (b : Nat) :
    Reach (visit ((bs ++ [b]).map (· + 1) ++ [0])) (negCfg [] (2 * b + 3) (dng (pushZX bs (zL blank)))) := by
  have h0 := reach_of (start (digs ((bs ++ [b]).map (· + 1) ++ [0]) blank))
  unfold visit
  rw [digs_append] at h0 ⊢
  have h1 := reach_of (sweep_right (bs ++ [b]) P (digs [0] blank))
  obtain ⟨Y, hY⟩ := eL_top b (pushAll bs P)
  have e1 : pushAll (bs ++ [b]) P = cons true Y := by rw [pushAll_snoc, hY]
  rw [e1] at h1
  have h2 := reach_of (b_rstart Y)
  have e2 : cons true (cons true Y) = rep b xr (zL (pushZX bs (zL blank))) := by
    rw [← e1, pushAll_zx, ← pushZX_snoc]; rfl
  have h3 := pre_xs b 1 (zL (pushZX bs (zL blank)))
  have h4 := bounce_prez (1 + 2 * b) (pushZX bs (zL blank))
  rw [show 1 + 2 * b + 2 = 2 * b + 3 by omega] at h4
  refine h0.trans (h1.trans (reach_eq h2 ?_ |>.trans (h3.trans h4)))
  show (⟨_, blank, .B⟩ : Config) = ⟨_, blank, .B⟩
  rw [← e2]; rfl

/-! ## The end of a reset -/

theorem dig_zR (a : Nat) (R : Tape) :
    cons false (cons false (rep a xr (zR R))) = dig (a + 1) (cons false (cons false R)) := by
  unfold dig
  rw [← rep_app_comm]
  have e := rep_rotate a [true, true] [false, true, true] [true, true, false] rfl
    (app [false, true, true] (cons false (cons false R)))
  show _ = cons false (cons false (app [true, true] (rep a [false, true, true] _)))
  rw [e]; rfl

theorem digs_swR : ∀ (as : List Nat) (C : Nat),
    cons false (cons false (swR as (cnt C))) = digs (as.map (· + 1) ++ [C]) blank
  | [], C => by
    show cons false (cons false (rep C xr (cons true (cons true blank)))) = dig C blank
    unfold dig
    have e := rep_rotate C [true, true] [false, true, true] [true, true, false] rfl blank
    show _ = cons false (cons false (app [true, true] (rep C [false, true, true] blank)))
    rw [e]; rfl
  | a :: as, C => by
    show cons false (cons false (rep a xr (zR (swR as (cnt C))))) = dig (a + 1) (digs (as.map (· + 1) ++ [C]) blank)
    rw [dig_zR, digs_swR as C]

/-- **End of a reset.**  Once the leading z is eaten, D sweeps to the left end: the digit list is
`[1, a₁+2, …, aₘ+2, C+1]`. -/
theorem reset_end (as : List Nat) (C : Nat) :
    Reach (negCfg as C (dng blank)) (visit (as.map (· + 1) ++ [C])) := by
  have h0 := reach_of (b_end (rep C xr (blocksL as (m1 (dng blank)))))
  have h1 := reach_of (b_xl C (blocksL as (m1 (dng blank))) (cons true (cons true blank)))
  have h2 := bsweep_left as (m1 (dng blank)) (cnt C)
  have h3 := reach_of (b_ml (dng blank) (swR as (cnt C)))
  have h4 := reach_of (b_lend (cons true (cons true (cons false (cons false (swR as (cnt C)))))))
  refine reach_eq (h0.trans (h1.trans (h2.trans (h3.trans h4)))) ?_
  show (⟨blank, _, .D⟩ : Config) = ⟨blank, _, .D⟩
  rw [← digs_swR]

/-! ## Resets with one phase -/

/-- **A reset in one phase.**  From the visit `[1, b₁+2, …, bₙ+2, b+2, 1]`, if the counter 2(b+2) - 1 covers all
`N` words left of the cursor (C = 2(b+2) - 1 - N), the next visit is `[1] ++ emitted ++ [C + 1]`, the digits
emitted by eating the words (`eatAll`) from the right. -/
theorem reset_one_phase (bs : List Nat) (b C : Nat) (h : 2 * b + 3 = C + (toksOf bs ++ [true]).length) :
    Reach (visit ((bs ++ [b]).map (· + 1) ++ [0]))
      (visit ((eatAll (.neg, []) (toksOf bs ++ [true])).2.map (· + 1) ++ [C])) := by
  have h1 := reset_start bs b
  rw [h] at h1
  have e : pushZX bs (zL blank) = wordsR (toksOf bs ++ [true]) blank := by
    rw [pushZX_toks, wordsR_append]; rfl
  rw [e] at h1
  have h2 := eat_all (toksOf bs ++ [true]) (.neg, []) C blank
  have h3 := reset_end (eatAll (.neg, []) (toksOf bs ++ [true])).2 C
  have hn := eatAll_last_z (.neg, []) (toksOf bs)
  have e3 : cfgS (eatAll (.neg, []) (toksOf bs ++ [true])).1 (eatAll (.neg, []) (toksOf bs ++ [true])).2 C (dng blank)
      = negCfg (eatAll (.neg, []) (toksOf bs ++ [true])).2 C (dng blank) := by
    rw [hn]; rfl
  rw [e3] at h2
  exact h1.trans (h2.trans h3)

end H140963
