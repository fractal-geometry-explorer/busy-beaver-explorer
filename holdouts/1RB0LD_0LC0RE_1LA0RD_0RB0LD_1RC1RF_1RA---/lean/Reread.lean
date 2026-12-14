import Machine
import ChainRules
import Overflow
import ReChain
import Ovf
import Room

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: a re-typed chain read again as an overflow chain

After an overflow the chain is a re-typed table chain (`Ovf.lean`) in front of the far end `1010`. Between
overflows it only counts, and at the next overflow the run reads it again as `1 0` and Q0 words `1000`, `1010`,
`110`, with the word boundaries moved: the far end has grown by two cells. `rr` does this re-reading from the far
end with at most three cells pending (`Pd`); `rr_cells` says it is an identity of tapes: whenever `rr` succeeds, the
re-typed chain *is* the overflow chain it lists, in front of `1 0` and two blank cells, with the pending cells
next to the head. Kernel only.
-/

namespace H122751

open TM

/-- Cells left over at the head's end of the re-reading. -/
inductive Pd where
  | e | one | onezero | onezeroone

def Pd.cells : Pd → Tape → Tape
  | .e, X => X
  | .one, X => cons true X
  | .onezero, X => cons false (cons true X)
  | .onezeroone, X => cons true (cons false (cons true X))

def t0b (b : Bool) : TReg := .t0 b

/-- One region of the re-typed chain, read after `p` pending cells: at most one Q0 word and new pending cells. -/
def rrStep : Pd → PR → Option (Option TReg × Pd)
  | .e, .j => some (some .t1, .e)
  | .e, .r (.t0 b) => some (some (.t0 b), .e)
  | .e, .r .t1 => some (some .t1, .e)
  | .e, .r (.t16 true) => some (none, .onezeroone)
  | .e, .r .t18 => some (none, .onezeroone)
  | .e, .r (.t6 true) => some (some (.t0 true), .e)
  | .e, .r .t7 => some (some (.t0 true), .e)
  | .one, .r (.t0 true) => some (some .t1, .onezero)
  | .one, .r (.t16 true) => some (some .t1, .one)
  | .one, .r .t18 => some (some .t1, .one)
  | .one, .r (.t4 b) => some (some (.t0 b), .e)
  | .one, .r (.t6 true) => some (some .t1, .onezero)
  | .one, .r .t7 => some (some .t1, .onezero)
  | .onezero, .r (.t0 true) => some (some (.t0 true), .onezero)
  | .onezero, .r (.t16 b) => some (some (.t0 b), .one)
  | .onezero, .r .t18 => some (some (.t0 true), .one)
  | .onezero, .r (.t6 b) => some (some (.t0 b), .onezero)
  | .onezero, .r .t7 => some (some (.t0 true), .onezero)
  | .onezeroone, .r (.t4 true) => some (some (.t0 true), .onezero)
  | _, _ => none

def optCons : Option TReg → List TReg → List TReg
  | none, W => W
  | some w, W => w :: W

/-- Re-read a re-typed chain (nearest the head first) in front of `1010`: Q0 words (nearest the head first) in front
of the end `1 0`, and the cells left over next to the head. -/
def rr : List PR → Option (List TReg × Pd)
  | [] => some ([], .onezero)
  | r :: rows =>
    match rr rows with
    | none => none
    | some (W, p) =>
      match rrStep p r with
      | none => none
      | some (w, p') => some (optCons w W, p')

theorem rrStep_cells (p : Pd) (r : PR) (w : Option TReg) (p' : Pd) (h : rrStep p r = some (w, p'))
    (W : List TReg) (X : Tape) : r.enc (p.cells (tencs W X)) = p'.cells (tencs (optCons w W) X) := by
  cases p <;> rcases r with x | _ <;> (try cases x) <;> (try cases ‹Bool›) <;>
    simp [rrStep] at h <;> (try obtain ⟨rfl, rfl⟩ := h) <;> rfl

/-- **The re-reading is an identity of tapes.** -/
theorem rr_cells : ∀ (rows : List PR) (W : List TReg) (p : Pd), rr rows = some (W, p) → ∀ Z : Tape,
    pencs rows (wd0t (wz Z)) = p.cells (tencs W (wo (wz Z))) := by
  intro rows
  induction rows with
  | nil =>
    intro W p h Z
    simp only [rr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons r rows ih =>
    intro W p h Z
    simp only [rr] at h
    split at h
    · simp at h
    · rename_i W0 p0 h0
      split at h
      · simp at h
      · rename_i w p1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        show r.enc (pencs rows (wd0t (wz Z))) = _
        rw [ih W0 p0 h0 Z]
        exact rrStep_cells p0 r w p1 h1 W0 (wo (wz Z))

/-- `k` words `1010` are `k` digits 1 of the top run. -/
theorem tencs_ones (k : Nat) (L : Tape) : tencs (List.replicate k (TReg.t0 true)) L = dones k L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate, tencs]; rw [ih]; rfl

theorem tencs_append (A B : List TReg) (L : Tape) : tencs (A ++ B) L = tencs A (tencs B L) := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, tencs]; rw [ih]

theorem rrStep_q0 (p : Pd) (r : PR) (w : Option TReg) (p' : Pd) (h : rrStep p r = some (w, p')) :
    ∀ x ∈ w, x = .t1 ∨ ∃ b, x = .t0 b := by
  cases p <;> rcases r with x | _ <;> (try cases x) <;> (try cases ‹Bool›) <;>
    simp [rrStep] at h <;> (try obtain ⟨rfl, rfl⟩ := h) <;> simp

theorem rr_q0 : ∀ (rows : List PR) (W : List TReg) (p : Pd), rr rows = some (W, p) → OnlyQ0 W := by
  intro rows
  induction rows with
  | nil =>
    intro W p h
    simp only [rr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; trivial
  | cons r rows ih =>
    intro W p h
    simp only [rr] at h
    split at h
    · simp at h
    · rename_i W0 p0 h0
      split at h
      · simp at h
      · rename_i w p1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hq := ih W0 p0 h0
        cases w with
        | none => exact hq
        | some x => exact ⟨rrStep_q0 p0 r (some x) p1 h1 x rfl, hq⟩

/-- **Counting refills the re-typed chain into an overflow chain.** `n` Q0 calls into a fitting re-typed chain
leave what `pabsorb` computes, and when `rr` reads that again, it is the listed chain of Q0 words in front of the
end `1 0` (two cells further out than before), with the pending cells next to the head. -/
theorem refill (rows full : List PR) (n : Nat) (hw : PWF rows) (ht : ∀ r ∈ rows.head?, r.ty = 0)
    (h : pabsorb rows n = some full) (W : List TReg) (p : Pd) (hr : rr full = some (W, p)) (Z : Tape) :
    Pn Q0 n (pencs rows (wd0t (wz Z))) (p.cells (tencs W (wo (wz Z)))) := by
  have := pchain_n rows 0 hw ht n full (wd0t (wz Z)) h
  rw [rr_cells full W p hr Z] at this
  exact this

theorem onlyQ0_append_left : ∀ (A B : List TReg), OnlyQ0 (A ++ B) → OnlyQ0 A
  | [], _, _ => trivial
  | _ :: A, B, h => ⟨h.1, onlyQ0_append_left A B h.2⟩

/-- **Two overflows in a row, when the first is absorbed.** An overflow chain with a long enough top run overflows;
if the break is absorbed on the way (`casc` ends in `Res.abs`), `n` more Q0 calls refill the re-typed chain, and
if `rr` reads it as `rs2` in front of a top run of `k2` digits 1 with nothing pending, then the tape is an overflow
chain again, and `ovf_long` applies to it as soon as `k2 ≥ 4·(number of 110 in rs2) + 2`. -/
theorem cycle_abs (Z : Tape) (k : Nat) (rs : List TReg) (m : Nat)
    (rows : List PR) (hc : casc rs k = some (m, .abs rows)) (n : Nat) (full : List PR)
    (h : pabsorb rows n = some full) (rs2 : List TReg) (k2 : Nat)
    (hr : rr full = some (rs2 ++ List.replicate k2 (.t0 true), .e)) :
    Pn Q0 (m + 1 + n) (tencs rs (dones k (wo (wz (wz Z))))) (tencs rs2 (dones k2 (wo (wz Z)))) ∧
      OnlyQ0 rs2 := by
  obtain ⟨L1, h1, h2⟩ := ovf (wz Z) k rs m _ hc
  have hok := casc_ok rs k m _ hc
  simp only [okOut, Bool.and_eq_true] at hok
  have h3 := refill rows full n (pwfb_spec _ hok.1) (headIs_spec _ _ hok.2) h _ _ hr Z
  rw [tencs_append, tencs_ones] at h3
  refine ⟨pn_cat _ _ _ _ _ (pn_cat _ 1 _ _ _ h1 ⟨_, h2, rfl⟩) h3, ?_⟩
  exact onlyQ0_append_left rs2 _ (rr_q0 full _ _ hr)

end H122751
