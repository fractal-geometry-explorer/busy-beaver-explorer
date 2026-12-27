import FarOps

/-!
# Many rounds at once, and the bound

`pure`: no cursor, `m` rounds.  `cross`: a cursor that enters a run crosses whole blocks of runs (`cross_list`,
repeated).  `walk`: a cursor inside a run, `2j` rounds.  `next` takes the first that fits, or one round of
`FarOps.lean`.  The bound comes from the length of the first run: after `n` steps the tape is blank beyond the
distance `n`, so a first run `(01)^m` takes more than `2m - 2` steps to write.
-/

namespace Cursor

set_option linter.unusedSectionVars false

open TM

variable [Tab]

/-! ## No cursor -/

/-- `m` rounds without a cursor: the first run is used up, `m` units come to the end. -/
def pure (m : Nat) (xs : List (List Nat × Nat)) (C : List Tok) : Option (List Tok) :=
  let K := match C with
    | [] => some 0
    | [.c [1] K] => some K
    | _ => none
  match K, peel xs with
  | some K, some _ => some (unsplit xs [.c [1] (K + m)])
  | _, _ => none

theorem pure_ok {m : Nat} {xs : List (List Nat × Nat)} {C W : List Tok} (hx : ∀ x ∈ flat xs, 2 ≤ x)
    (h : pure m xs C = some W) : Reach (E (run m (Ch (flat xs) (den blank C)))) (E (den blank W)) := by
  unfold pure at h
  simp only at h
  split at h
  · rename_i K y hK hp
    obtain ⟨ys, a⟩ := y
    cases h
    have hC : den blank C = ones K := by
      split at hK
      · cases hK; rfl
      · cases hK; simp only [ones, ← blk_ones]; rfl
      · cases hK
    have e := flat_peel _ _ _ hp
    rw [e] at hx
    have h1 := end_rounds (xs := flat ys) (fun x hx' => hx x (List.mem_append_left _ hx')) a
      (hx a (List.mem_append_right _ (List.mem_singleton_self a))) m K
    rw [hC, den_unsplit, e, Ch_app, Ch_app]
    simp only [den, one, blk_ones]
    exact h1
  · cases h

/-! ## A cursor inside a run -/

/-- Double rounds: `a "0" b -> a+6j "0" b-2j`, or in the first run `m "0" b -> m+4j "0" b-2j`. -/
def walks (m : Nat) (xs : List (List Nat × Nat)) (C : List Tok) : Option (List Tok) :=
  match C with
  | .o :: .r b :: X =>
    match peel xs with
    | some (ys, a) =>
      let j := min (b / 2) ((m - 1) / 2)
      if j = 0 then none
      else some (pushR (m - 2 * j) (unsplit ys (pushP (a + 6 * j) (bitB (pushR (b - 2 * j) X)))))
    | none =>
      let j := b / 2
      if j = 0 ∨ xs ≠ [] then none
      else some (pushR (m + 4 * j) (bitB (pushR (b - 2 * j) X)))
  | _ => none

theorem walks_ok {m : Nat} {xs : List (List Nat × Nat)} {C W : List Tok} (hx : ∀ x ∈ flat xs, 2 ≤ x)
    (h : walks m xs C = some W) : Reach (E (run m (Ch (flat xs) (den blank C)))) (E (den blank W)) := by
  unfold walks at h
  split at h
  · rename_i b X
    split at h
    · rename_i ys a hp
      have e := flat_peel _ _ _ hp
      rw [e] at hx
      simp only at h
      generalize hj : min (b / 2) ((m - 1) / 2) = j at h
      split at h
      · cases h
      · cases h
        have hb : b = 2 * j + (b - 2 * j) := by omega
        have hm : m = (m - 2 * j - 1) + 1 + 2 * j := by omega
        have h1 := walk (xs := flat ys) (fun x hx' => hx x (List.mem_append_left _ hx')) j (m - 2 * j - 1) a
          (b - 2 * j) (den blank X)
        rw [← hb, ← hm, show m - 2 * j - 1 + 1 = m - 2 * j by omega] at h1
        rw [den_pushR, den_unsplit, den_pushP, den_bitB, den_pushR, e, Ch_app]
        exact h1
    · simp only at h
      generalize hj : b / 2 = j at h
      split at h
      · cases h
      · rename_i hc
        cases h
        have hxs : xs = [] := Decidable.byContradiction fun hn => hc (Or.inr hn)
        subst hxs
        have hb : b = 2 * j + (b - 2 * j) := by omega
        have h1 := first_walk j m (b - 2 * j) (den blank X)
        rw [← hb] at h1
        rw [den_pushR, den_bitB, den_pushR]
        exact h1
  · cases h

/-! ## A cursor that enters a run -/

theorem two_le_trip (ns : List Nat) : ∀ (md : Mode) (n : Nat), 1 ≤ n → (∀ x ∈ ns, 1 ≤ x) →
    (∀ x ∈ (trip md n ns).1, 2 ≤ x) ∧ 1 ≤ (trip md n ns).2.2.1 := by
  induction ns with
  | nil => intro md n hn _; exact ⟨by simp [trip], hn⟩
  | cons k ks ih =>
    intro md n hn hk
    have h := ih (crossing md n).2.1 k (hk k (List.mem_cons_self ..)) (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    refine ⟨?_, h.2⟩
    intro x hx
    simp only [trip] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact two_le_crossing md n hn
    · exact h.1 x hx

/-- A block that brings the cursor back to the same entry, `q` times. -/
theorem cross_blk {md : Mode} {n cost : Nat} {p out : List Nat} (hn : 1 ≤ n) (hp : ∀ x ∈ p, 1 ≤ x)
    (ht : trip md n p = (out, md, n, cost)) (T : Tape) (q : Nat) : ∀ (m : Nat) (xs : List Nat), (∀ x ∈ xs, 2 ≤ x) →
    Reach (E (run (m + 1 + q * cost) (Ch xs (ent md n (Ch (blk p q) T)))))
      (E (run (m + 1) (Ch (xs ++ blk out q) (ent md n T)))) := by
  induction q with
  | zero => intro m xs _; simp only [blk, List.replicate_zero, List.flatten_nil, List.append_nil, Nat.zero_mul]
            exact Reach.refl _
  | succ q ih =>
    intro m xs hx
    have h1 := cross_list p md n (m + q * cost) xs (Ch (blk p q) T) hx hn hp
    have ho := (two_le_trip p md n hn hp).1
    rw [ht] at h1 ho
    simp only at h1 ho
    have h2 := ih m (xs ++ out) (by
      intro x hx'; rcases List.mem_append.mp hx' with h | h
      · exact hx x h
      · exact ho x h)
    rw [blk_succ, blk_succ, Ch_app, show m + 1 + (q + 1) * cost = m + q * cost + 1 + cost by
      rw [Nat.succ_mul]; omega, ← List.append_assoc]
    refine Reach.trans h1 ?_
    rw [show m + q * cost + 1 = m + 1 + q * cost by omega]
    exact h2

theorem blk_double (p : List Nat) (q : Nat) : blk (p ++ p) q = blk p (2 * q) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [blk_succ, ih, show 2 * (q + 1) = 2 * q + 1 + 1 by omega, blk_succ, blk_succ, List.append_assoc]

/-- The block `out^q`, as copies of one run if all runs are equal. -/
def outBlk (out : List Nat) (q : Nat) : List Nat × Nat :=
  match out with
  | [] => (out, q)
  | x :: _ => if out = List.replicate out.length x then ([x], q * out.length) else (out, q)

theorem outBlk_ok (out : List Nat) (q : Nat) : blk (outBlk out q).1 (outBlk out q).2 = blk out q := by
  unfold outBlk
  split
  · rfl
  · rename_i x t
    split
    · rename_i h
      generalize (x :: t).length = l at h ⊢
      rw [h]
      have e : ∀ K, blk [x] K = List.replicate K x := by
        intro K; induction K with
        | zero => rfl
        | succ K ih => rw [blk_succ, ih]; rfl
      rw [e, blk, List.flatten_replicate_replicate]
    · rfl

/-- The state of a crossing: the cursor enters a run of length `n` in mode `md`; budget `m`; the runs behind it (last
first) and the list in front of it. -/
structure Cr where
  md : Mode
  n : Nat
  m : Nat
  acc : List (List Nat × Nat)
  base : List Tok

def Cr.tape (s : Cr) : Tape := run s.m (Ch (flat s.acc.reverse) (ent s.md s.n (den blank s.base)))

def Cr.Good (s : Cr) : Prop := 1 ≤ s.m ∧ 1 ≤ s.n ∧ ∀ x ∈ flat s.acc.reverse, 2 ≤ x

/-- Whole copies of the block in front, if they bring the cursor back to the same entry (`p` is the pattern or the
pattern twice, `k` the copies there are, `rest q` what is left after `q` of them). -/
def crBlk (s : Cr) (p : List Nat) (k : Nat) (rest : Nat → List Tok) : Option Cr :=
  let t := trip s.md s.n p
  if t.2.1 = s.md ∧ t.2.2.1 = s.n ∧ 0 < t.2.2.2 then
    let q := min k ((s.m - 1) / t.2.2.2)
    if q = 0 then none else some { s with m := s.m - q * t.2.2.2, acc := outBlk t.1 q :: s.acc, base := rest q }
  else none

theorem crBlk_ok {s s' : Cr} {p : List Nat} {k : Nat} {rest : Nat → List Tok} (hs : s.Good) (hp : ∀ x ∈ p, 1 ≤ x)
    (hr : ∀ q, q ≤ k → den blank s.base = Ch (blk p q) (den blank (rest q))) (h : crBlk s p k rest = some s') :
    Reach (E s.tape) (E s'.tape) ∧ s'.Good := by
  obtain ⟨hm, hn, hx⟩ := hs
  unfold crBlk at h
  simp only at h
  split at h
  · rename_i hc
    generalize hq : min k ((s.m - 1) / (trip s.md s.n p).2.2.2) = q at h
    split at h
    · cases h
    · cases h
      have ht : trip s.md s.n p = ((trip s.md s.n p).1, s.md, s.n, (trip s.md s.n p).2.2.2) := by
        ext1; · rfl
        ext1; · exact hc.1
        ext1; · exact hc.2.1
        rfl
      have ho := (two_le_trip p s.md s.n hn hp).1
      generalize (trip s.md s.n p).2.2.2 = cost at hc ht hq ⊢
      generalize (trip s.md s.n p).1 = out at ht ho ⊢
      have hle : q * cost ≤ s.m - 1 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega : q ≤ (s.m - 1) / cost)) (Nat.div_mul_le_self ..)
      have h1 := cross_blk hn hp ht (den blank (rest q)) q (s.m - q * cost - 1) _ hx
      rw [show s.m - q * cost - 1 + 1 + q * cost = s.m by omega, show s.m - q * cost - 1 + 1 = s.m - q * cost by omega,
        ← hr q (by omega)] at h1
      have e : flat (outBlk out q :: s.acc).reverse = flat s.acc.reverse ++ blk out q := by
        rw [List.reverse_cons, flat_append]; simp only [flat, List.append_nil, outBlk_ok]
      refine ⟨?_, ?_, hn, ?_⟩
      · unfold Cr.tape; simp only [e]; exact h1
      · simp only; omega
      · simp only [e]
        intro x hx'
        rcases List.mem_append.mp hx' with h | h
        · exact hx x h
        · exact ho x (mem_blk h)
  · cases h

/-- One run crossed. -/
def crOne (s : Cr) (k : Nat) (T : List Tok) : Option Cr :=
  let c := crossing s.md s.n
  if c.2.2 < s.m then some ⟨c.2.1, k, s.m - c.2.2, ([c.1], 1) :: s.acc, T⟩ else none

theorem crOne_ok {s s' : Cr} {k : Nat} {T : List Tok} (hs : s.Good) (hk : 1 ≤ k)
    (hT : den blank s.base = P k (den blank T)) (h : crOne s k T = some s') :
    Reach (E s.tape) (E s'.tape) ∧ s'.Good := by
  obtain ⟨hm, hn, hx⟩ := hs
  unfold crOne at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    have h1 := cross_run hx s.md (s.m - (crossing s.md s.n).2.2 - 1) s.n k (den blank T) hn hk
    rw [show s.m - (crossing s.md s.n).2.2 - 1 + 1 + (crossing s.md s.n).2.2 = s.m by omega,
      show s.m - (crossing s.md s.n).2.2 - 1 + 1 = s.m - (crossing s.md s.n).2.2 by omega, ← hT] at h1
    have e : flat (([(crossing s.md s.n).1], 1) :: s.acc).reverse =
        flat s.acc.reverse ++ [(crossing s.md s.n).1] := by
      rw [List.reverse_cons, flat_append]; simp only [flat, List.append_nil, blk_one]
    refine ⟨?_, ?_, hk, ?_⟩
    · unfold Cr.tape; simp only [e, Ch_app]; exact h1
    · simp only; omega
    · simp only [e]
      intro x hx'
      rcases List.mem_append.mp hx' with h | h
      · exact hx x h
      · rw [List.mem_singleton.mp h]; exact two_le_crossing _ _ hn
  · cases h

/-- One move of a crossing: copies of the block in front, copies of two of them, or one run. -/
def crStep (s : Cr) : Option Cr :=
  match s.base with
  | .c (x :: p) k :: T =>
    if k = 0 ∨ ¬ (x :: p).all (1 ≤ ·) then none else
    let single := crOne s x (sing p (cop (x :: p) (k - 1) T))
    if k = 1 ∧ p = [] then single else
    match crBlk s (x :: p) k (fun q => cop (x :: p) (k - q) T) with
    | some s' => some s'
    | none =>
      match (if k = 1 then none else
          crBlk s ((x :: p) ++ (x :: p)) (k / 2) (fun q => cop (x :: p) (k - 2 * q) T)) with
      | some s' => some s'
      | none => single
  | _ => none

theorem crStep_ok {s s' : Cr} (hs : s.Good) (h : crStep s = some s') : Reach (E s.tape) (E s'.tape) ∧ s'.Good := by
  unfold crStep at h
  split at h
  · rename_i x p k T hb
    split at h
    · cases h
    · rename_i hc
      have hc' : k ≠ 0 ∧ (x :: p).all (1 ≤ ·) = true := by
        constructor
        · intro h; exact hc (Or.inl h)
        · exact Decidable.byContradiction fun h => hc (Or.inr h)
      have hp : ∀ y ∈ x :: p, 1 ≤ y := by
        intro y hy; have := List.all_eq_true.mp hc'.2 y hy; simpa using this
      have hone : crOne s x (sing p (cop (x :: p) (k - 1) T)) = some s' →
          Reach (E s.tape) (E s'.tape) ∧ s'.Good := by
        refine crOne_ok hs (hp x (List.mem_cons_self ..)) ?_
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [hb]; simp only [den, one, den_sing, den_cop, Nat.add_sub_cancel, blk_succ, Ch_app]; rfl
      simp only at h
      split at h
      · exact hone h
      · split at h
        · rename_i s1 h1
          cases h
          refine crBlk_ok hs hp (fun q hq => ?_) h1
          rw [hb]; simp only [den, one, den_cop]
          rw [← Ch_app, ← blk_add, show q + (k - q) = k by omega]
        · split at h
          · rename_i s1 h1
            cases h
            split at h1
            · cases h1
            · refine crBlk_ok hs (fun y hy => ?_) (fun q hq => ?_) h1
              · rcases List.mem_append.mp hy with h | h <;> exact hp y h
              · rw [hb]; simp only [den, one, den_cop]
                rw [blk_double, ← Ch_app, ← blk_add, show 2 * q + (k - 2 * q) = k by omega]
          · exact hone h
  · cases h

def crRun : Nat → Cr → Cr
  | 0, s => s
  | f + 1, s =>
    match crStep s with
    | some s' => crRun f s'
    | none => s

theorem crRun_ok (f : Nat) : ∀ {s : Cr}, s.Good → Reach (E s.tape) (E (crRun f s).tape) := by
  induction f with
  | zero => intro s _; exact Reach.refl _
  | succ f ih =>
    intro s hs
    unfold crRun
    split
    · rename_i s' h
      have h1 := crStep_ok hs h
      exact Reach.trans h1.1 (ih h1.2)
    · exact Reach.refl _

/-- The entry of a cursor, read off a list. -/
def entry : List Tok → Option (Mode × Nat × List Tok)
  | .c [1] 1 :: .i :: .i :: .o :: .r n :: T => some (.B, n, T)
  | .c [1] 1 :: .i :: .r n :: T => some (.A, n + 1, T)
  | .c [1] 1 :: .i :: T => some (.A, 1, T)
  | _ => none

theorem entry_ok {C T : List Tok} {md : Mode} {n : Nat} (h : entry C = some (md, n, T)) :
    den blank C = ent md n (den blank T) := by
  unfold entry at h
  split at h <;> cases h <;> rfl

/-- The same entry as a list. -/
def entOut : Mode → Nat → List Tok → List Tok
  | .A, n, T => .c [1] 1 :: .i :: pushR (n - 1) T
  | .B, n, T => .c [1] 1 :: .i :: .i :: .o :: pushR n T

theorem entOut_ok (md : Mode) (n : Nat) (T : List Tok) : den blank (entOut md n T) = ent md n (den blank T) := by
  cases md <;> simp only [entOut, den, one, den_pushR, blk_one] <;> rfl

/-- A cursor that enters a run crosses all it can. -/
def cross (m : Nat) (xs : List (List Nat × Nat)) (C : List Tok) : Option (List Tok) :=
  match entry C with
  | none => none
  | some (md, n, T) =>
    if m = 0 ∨ n = 0 then none else
    match crStep ⟨md, n, m, xs.reverse, T⟩ with
    | none => none
    | some s =>
      let s := crRun 1000000 s
      some (pushR s.m (unsplit s.acc.reverse (entOut s.md s.n s.base)))

theorem cross_ok {m : Nat} {xs : List (List Nat × Nat)} {C W : List Tok} (hx : ∀ x ∈ flat xs, 2 ≤ x)
    (h : cross m xs C = some W) : Reach (E (run m (Ch (flat xs) (den blank C)))) (E (den blank W)) := by
  unfold cross at h
  split at h
  · cases h
  · rename_i md n T he
    split at h
    · cases h
    · rename_i hc
      split at h
      · cases h
      · rename_i s hs
        cases h
        have hg : Cr.Good ⟨md, n, m, xs.reverse, T⟩ :=
          ⟨by show 1 ≤ m; omega, by show 1 ≤ n; omega, by simpa only [List.reverse_reverse] using hx⟩
        have h1 := crStep_ok hg hs
        have h2 := Reach.trans h1.1 (crRun_ok 1000000 h1.2)
        rw [den_pushR, den_unsplit, entOut_ok, entry_ok he]
        simpa only [Cr.tape, List.reverse_reverse] using h2

/-! ## The whole program -/

/-- One move from the start of a round to the start of a later one. -/
def next (R : List Tok) : Option (List Tok) :=
  let (m, R') := match R with
    | .r m :: T => (m, T)
    | T => (0, T)
  let xs := (split R').1
  let C := (split R').2
  match (if m = 0 then none else pure m xs C) with
  | some W => some W
  | none =>
    match cross m xs C with
    | some W => some W
    | none =>
      match walks m xs C with
      | some W => some W
      | none => oneRound R

theorem next_ok {R W : List Tok} (h : next R = some W) : Reach (E (den blank R)) (E (den blank W)) := by
  unfold next at h
  generalize hy : (match R with | .r m :: T => (m, T) | T => (0, T)) = y at h
  obtain ⟨m, R'⟩ := y
  have h0 : den blank R = run m (den blank R') := by
    split at hy <;> cases hy <;> rfl
  have hs := den_split blank R'
  simp only at h
  rw [hs.1] at h0
  split at h
  · rename_i W' hW
    cases h
    split at hW
    · cases hW
    · rw [h0]; exact pure_ok hs.2 hW
  · split at h
    · rename_i hW; cases h; rw [h0]; exact cross_ok hs.2 hW
    · split at h
      · rename_i hW; cases h; rw [h0]; exact walks_ok hs.2 hW
      · exact oneRound_ok h

/-- The first run has at least `M` pairs. -/
def big (M : Nat) : List Tok → Bool
  | .r m :: _ => decide (M ≤ m)
  | _ => false

theorem big_ok {M : Nat} {R : List Tok} (h : big M R = true) : ∃ m T, R = .r m :: T ∧ M ≤ m := by
  unfold big at h
  split at h
  · rename_i m T; exact ⟨m, T, rfl, by simpa using h⟩
  · cases h

/-- Moves until the first run has at least `M` pairs. -/
def upTo (M : Nat) : Nat → List Tok → Option (List Tok)
  | 0, _ => none
  | f + 1, R =>
    if big M R then some R else
    match next R with
    | none => none
    | some R' => upTo M f R'

theorem upTo_ok (M f : Nat) : ∀ {R W : List Tok}, upTo M f R = some W →
    Reach (E (den blank R)) (E (den blank W)) ∧ ∃ m T, W = .r m :: T ∧ M ≤ m := by
  induction f with
  | zero => intro R W h; cases h
  | succ f ih =>
    intro R W h
    unfold upTo at h
    split at h
    · rename_i hc
      cases h
      exact ⟨Reach.refl _, big_ok hc⟩
    · split at h
      · cases h
      · rename_i R' hn
        have h1 := ih h
        exact ⟨Reach.trans (next_ok hn) h1.1, h1.2⟩

/-- After `n` steps from blank tape the tape is blank beyond the distance `n`. -/
theorem blank_beyond (n : Nat) (q : St) : ∀ {c : TM.Cfg St}, steps n (blankCfg q) = some c →
    (∀ i, n ≤ i → c.l i = false) ∧ ∀ i, n < i → c.r i = false := by
  induction n with
  | zero => intro c h; cases h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro c h
    obtain ⟨d, hd⟩ := steps_le trans (a := n) (b := 1) h
    have hn := ih hd
    obtain ⟨l, r, s⟩ := d
    have h1 : step trans (⟨l, r, s⟩ : TM.Cfg St) = some c := by
      rcases hs : step trans (⟨l, r, s⟩ : TM.Cfg St) with _ | e
      · have := steps_halt trans hd hs 0
        rw [show n + (0 + 1) = n + 1 by omega] at this
        rw [show TM.steps trans (n + 1) (blankCfg q) = some c from h] at this; cases this
      · have h2 : TM.steps trans 1 (⟨l, r, s⟩ : TM.Cfg St) = some e := by simp only [TM.steps, hs]
        have := steps_seq trans hd h2
        rw [show TM.steps trans (n + 1) (blankCfg q) = some c from h] at this
        exact this.symm
    simp only [step] at h1
    split at h1
    · cases h1
    · cases h1
      refine ⟨fun i hi => ?_, fun i hi => hn.2 (i + 1) (by omega)⟩
      cases i with
      | zero => omega
      | succ i => exact hn.1 i (by omega)
    · cases h1
      refine ⟨fun i hi => hn.1 (i + 1) (by omega), fun i hi => ?_⟩
      match i, hi with
      | 0, hi => omega
      | 1, hi => omega
      | i + 2, hi => exact hn.2 (i + 1) (by omega)

theorem run_at (m : Nat) (X : Tape) : run (m + 1) X (2 * m + 1) = true := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

/-- The run from blank tape in state `q`, followed until the first run has `M` pairs, at most `f` moves. -/
def goes (q : St) (M f : Nat) : Bool :=
  match loop (turn 20) false 5000 [] [] q with
  | none => false
  | some R => (upTo M f R).isSome

/-- **The bound.**  If the program gets to a first run of `M` pairs, the table makes `2M - 1` steps from blank tape
without halting. -/
theorem far {q : St} {M f : Nat} (hM : 1 ≤ M) (h : goes q M f = true) :
    ∀ N, N < 2 * M → ∃ c, steps N (blankCfg q) = some c := by
  unfold goes at h
  split at h
  · cases h
  · rename_i R hR
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp h
    have h1 := loop_ok (turn_ok 20) (bd := false) (b := blank) (fun _ => rfl) _ hR
    obtain ⟨h2, m, T, rfl, hm⟩ := upTo_ok _ _ hW
    obtain ⟨n, hn⟩ : Reach (blankCfg q) _ := Reach.trans h1 h2
    have hb := (blank_beyond n q hn).2
    have hlen : 2 * m - 1 ≤ n := by
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      refine Decidable.byContradiction fun hc => ?_
      have := hb (2 * m + 1) (by omega)
      rw [show ((⟨blank, den blank (.r (m + 1) :: T), .A⟩ : TM.Cfg St).r (2 * m + 1)) = true from run_at m _] at this
      cases this
    intro N hN
    rw [show n = N + (n - N) by omega] at hn
    exact steps_le trans hn

end Cursor
