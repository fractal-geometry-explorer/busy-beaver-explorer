import AllRounds

/-!
# The three runs reach their round starts

By evaluation in compiled code (`native_decide`) of the list simulator of `TM/Fin.lean`.  With `SameTable.lean`: each of
the three machines halts from blank tape only if rounds of `Next` lead from its start to a hard round.  With
`AllRounds.lean`: it halts if rounds, ordinary or hard, lead from there to a first block that is `Fatal`.
-/

namespace H97509
open TM

def repL : Nat → List Bool → List Bool → List Bool
  | 0, _, s => s
  | n + 1, w, s => w ++ repL n w s

theorem app_repL (n : Nat) (w s : List Bool) : app (repL n w s) blank = rep n w (app s blank) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repL, ← app_app, ih]; rfl

def restL : Nat → List Bool
  | 0 => [t,f,t,t]
  | 1 => [t,f,t,t,t,f,t,t]
  | n + 2 => [t,f,t,t,t,f,f,f] ++ repL (v n) [f,t,f,f,f] (restL n)

theorem app_restL : ∀ m, app (restL m) blank = rest m
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [restL, ← app_app, app_repL, app_restL n]; rfl

def YtL : List Nat → Nat → List Bool
  | [], N => repL N [t,f,t,f,f] [t]
  | n :: r, N => repL n [t,f,t,f,f] ([t,f,f,f] ++ YtL r N)

theorem app_YtL : ∀ r N, app (YtL r N) blank = Yt r N
  | [], N => by rw [YtL, app_repL]; rfl
  | n :: r, N => by rw [YtL, app_repL, ← app_app, app_YtL r N]; rfl

/-- a round start as two lists -/
def Nums.lists (s : Nums) : FCfg St :=
  ⟨[t,f,t,t,t,f,f,f] ++ repL (v s.m) [f,t,f,f,f] (restL s.m),
    [f,f,f,f,t,f,t] ++ repL s.j [t,f,t,f,f] ([t,f,f,f] ++ YtL s.r s.N), .B⟩

theorem lists_cfg (s : Nums) : s.lists.toCfg = s.cfg := by
  unfold Nums.lists FCfg.toCfg
  rw [← app_app, app_repL, app_restL, ← app_app, app_repL, ← app_app, app_YtL]; rfl

/-- equal up to blank cells at the end -/
def eqz : List Bool → List Bool → Bool
  | [], [] => true
  | a :: l, [] => !a && eqz l []
  | [], b :: m => !b && eqz [] m
  | a :: l, b :: m => a == b && eqz l m

theorem eqz_app : ∀ l m, eqz l m = true → app l blank = app m blank
  | [], [], _ => rfl
  | a :: l, [], h => by
    simp only [eqz, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app_cons, eqz_app l [] h.2, h.1]; exact cons_false_blank
  | [], b :: m, h => by
    simp only [eqz, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app_cons, ← eqz_app [] m h.2, h.1]; exact cons_false_blank.symm
  | a :: l, b :: m, h => by
    simp only [eqz, Bool.and_eq_true, beq_iff_eq] at h
    rw [app_cons, app_cons, eqz_app l m h.2, h.1]

/-- does the run from blank tape in state `q` stand at the round start `s` after `n` steps? -/
def at_ (q : St) (n : Nat) (s : Nums) : Bool :=
  match fsteps n (FCfg.blank q) with
  | none => false
  | some c => c.st == .B && eqz c.l s.lists.l && eqz c.r s.lists.r

theorem at_reach {q : St} {n : Nat} {s : Nums} (h : at_ q n s = true) : steps n (blankCfg q) = some s.cfg := by
  unfold at_ at h
  split at h
  · cases h
  · rename_i c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [H97509.steps, blank_reaches _ hc, ← lists_cfg]
    obtain ⟨l, r, q'⟩ := c
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    simp only [FCfg.toCfg]
    rw [eqz_app _ _ h1, eqz_app _ _ h2]; rfl

theorem reach0 : steps 40585669 (blankCfg .A) = some start0.cfg := at_reach (by native_decide)
theorem reach1 : steps 9636175 (blankCfg .C) = some start1.cfg := at_reach (by native_decide)
theorem reach2 : steps 735198450 (blankCfg .D) = some start2.cfg := at_reach (by native_decide)

/-- **1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA--- halts from blank tape only at a hard round.** -/
theorem main0 (h : Halts H97509.trans (blankCfg .A)) : ∃ s, Nexts start0 s ∧ Good s ∧ Hard s := halts0 good0 reach0 h
/-- **1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD--- halts from blank tape only at a hard round.** -/
theorem main1 (h : Halts trans1 (blankCfg .A)) : ∃ s, Nexts start1 s ∧ Good s ∧ Hard s := halts1 good1 reach1 h
/-- **1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC--- halts from blank tape only at a hard round.** -/
theorem main2 (h : Halts trans2 (blankCfg .A)) : ∃ s, Nexts start2 s ∧ Good s ∧ Hard s := halts2 good2 reach2 h

/-- **A run of rounds from the start to a fatal block is a proof that the machine halts from blank tape.** -/
theorem halt0 {t : Nums} (h : Rounds start0 t) (hf : Fatal t) : Halts H97509.trans (blankCfg .A) :=
  fatal_halts good0 reach0 h hf
theorem halt1 {t : Nums} (h : Rounds start1 t) (hf : Fatal t) : Halts trans1 (blankCfg .A) :=
  fatal_halts1 good1 reach1 h hf
theorem halt2 {t : Nums} (h : Rounds start2 t) (hf : Fatal t) : Halts trans2 (blankCfg .A) :=
  fatal_halts2 good2 reach2 h hf

/-- **The same as a statement about the function `nstep` of `RoundMap.lean`: `k` steps from the start to a fatal
start prove a halt from blank tape.** -/
theorem halt0_iter {k : Nat} {t : Nums} (h : iter k start0 = some t) (hf : fatal t = true) :
    Halts H97509.trans (blankCfg .A) := halt0 (iter_rounds k good0 h).1 (fatal_spec hf)
theorem halt1_iter {k : Nat} {t : Nums} (h : iter k start1 = some t) (hf : fatal t = true) :
    Halts trans1 (blankCfg .A) := halt1 (iter_rounds k good1 h).1 (fatal_spec hf)
theorem halt2_iter {k : Nat} {t : Nums} (h : iter k start2 = some t) (hf : fatal t = true) :
    Halts trans2 (blankCfg .A) := halt2 (iter_rounds k good2 h).1 (fatal_spec hf)

#print axioms main0
#print axioms main1
#print axioms main2
#print axioms halt0
#print axioms halt1
#print axioms halt2
#print axioms halt0_iter
#print axioms halt1_iter
#print axioms halt2_iter

end H97509
