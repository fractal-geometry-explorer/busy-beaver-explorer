import TM

/-!
# Dialogues: a half tape that is entered very many times, checked block by block

The head stands at the left border of a half tape `R` and enters it again and again.  A *letter* `⟨q, a, r⟩` is one
visit: the head enters `R` in state `q` and comes back in state `r` (with `a = some p` it enters again in state `q` each
time it comes back in state `p`, until it comes back in state `r`).  A *dialogue* is a list of letters, and
`Side δ d n R R'` says that `R` answers the dialogue `d`, in at least `n` steps, and becomes `R'`.

Put a block of cells `b` in front of `R`.  If `b`, entered with the dialogue `i`, enters `R` with the dialogue `o` and
becomes `b'` (`Seg i o b b'`), then `b R` answers `i` whenever `R` answers `o`.  Dialogues of 10^1000 letters are short
lists of repeated words (`Runs`), and one copy of a word that leaves the block as it was may be repeated any number of
times.  `chain` follows a dialogue through all the blocks of a tape from pieces that some program proposes (`Piece`);
nothing about that program is assumed.  Main theorem: `chain_sound`.
-/

namespace TM.Dlg

/-- One letter of a dialogue: the head enters in state `q` and comes back in state `r`; with `a = some p` it enters
again in `q` each time it comes back in `p`, until it comes back in `r`. -/
structure Letter (Q : Type) where
  q : Q
  a : Option Q
  r : Q
  deriving DecidableEq

/-- Words with their numbers of repetitions. -/
abbrev Runs (Q : Type) := List (List (Letter Q) × Nat)

section
variable {Q : Type} [DecidableEq Q]

def copies {α : Type} : Nat → List α → List α
  | 0, _ => []
  | n + 1, w => w ++ copies n w

/-- Do the first `n` letters agree? -/
def agree : Nat → List (Letter Q) → List (Letter Q) → Bool
  | 0, _, _ => true
  | n + 1, x :: a, y :: b => if x = y then agree n a b else false
  | _ + 1, _, _ => false

/-- The shortest `p` from `p` on so that `w`, of length `L`, is copies of its first `p` letters; `r` is `w` without them. -/
def rootFrom (w : List (Letter Q)) (L : Nat) : Nat → Nat → List (Letter Q) → Nat
  | 0, _, _ => L
  | f + 1, p, r => if 2 * p > L then L else
      if L % p = 0 ∧ agree (L - p) w r = true then p else rootFrom w L f (p + 1) (r.drop 1)

/-- The shortest `p` from `p` on so that `w`, of length `L`, begins with the same `p` letters twice, or 0; `r` is `w`
without the first `p`. -/
def squareFrom (w : List (Letter Q)) (L : Nat) : Nat → Nat → List (Letter Q) → Nat
  | 0, _, _ => 0
  | f + 1, p, r => if 2 * p > L then 0 else
      if agree p w r = true then p else squareFrom w L f (p + 1) (r.drop 1)

/-- Add `m` copies of `v` behind the runs `s` (last run first), in a short form. -/
def push : Nat → Runs Q → List (Letter Q) → Nat → Runs Q
  | 0, s, v, m => (v, m) :: s
  | f + 1, s, v, m =>
    if v = [] ∨ m = 0 then s else
    let L := v.length
    let p := rootFrom v L L 1 (v.drop 1)
    if p ≠ L ∧ copies (L / p) (v.take p) = v then push f s (v.take p) (L / p * m) else
    if m = 1 ∧ 24 < L then push f (push f s (v.take 12) 1) (v.drop 12) 1 else
    match s with
    | [] => [(v, m)]
    | (w, n) :: s' =>
      if w = v then (w, n + m) :: s'
      else if m = 1 ∧ n = 1 ∧ L + w.length ≤ 24 then
        let c := w ++ v
        let n := L + w.length
        let rc := c.reverse
        let q := squareFrom rc n n 1 (rc.drop 1)
        if q = 0 then (c, 1) :: s' else
        let pre := c.take (n - 2 * q)
        let x := c.drop (n - q)
        if pre ++ (x ++ x) = c then
          if pre = [] then push f s' x 2 else push f (push f s' pre 1) x 2
        else (c, 1) :: s'
      else if m = 1 ∧ 1 < n ∧ v.take w.length = w then push f ((w, n + 1) :: s') (v.drop w.length) 1
      else if n = 1 ∧ 1 < m ∧ w.drop (w.length - L) = v then
        let pre := w.take (w.length - L)
        if pre ++ v = w then (v, m + 1) :: (if pre = [] then s' else (pre, 1) :: s') else (v, m) :: s
      else (v, m) :: s

end

section
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The head enters `R` in state `s` and comes back in state `r` after at least `n` steps; `R` becomes `R'`. -/
def Visit (n : Nat) (s r : Q) (R R' : Tape) : Prop :=
  ∀ L : Tape, ∃ k, n ≤ k ∧ steps δ k ⟨L, R, s⟩ = some ⟨tail L, cons (L 0) R', r⟩

/-- `m` visits in state `s` that come back in state `a`, then one that comes back in state `r`. -/
def Again (s a r : Q) : Nat → Nat → Tape → Tape → Prop
  | 0, n, R, R' => Visit δ n s r R R'
  | m + 1, n, R, R' => ∃ n₁ n₂ R₁, n ≤ n₁ + n₂ ∧ Visit δ n₁ s a R R₁ ∧ Again s a r m n₂ R₁ R'

def Ans (x : Letter Q) (n : Nat) (R R' : Tape) : Prop :=
  match x.a with
  | none => Visit δ n x.q x.r R R'
  | some a => ∃ m, Again δ x.q a x.r m n R R'

/-- The half tape answers the letters in order. -/
def Side : List (Letter Q) → Nat → Tape → Tape → Prop
  | [], n, R, R' => n = 0 ∧ R' = R
  | x :: d, n, R, R'' => ∃ a b R', n = a + b ∧ Ans δ x a R R' ∧ Side d b R' R''

theorem Side.append {c d : List (Letter Q)} {n m : Nat} {R R' R'' : Tape} (h₁ : Side δ c n R R')
    (h₂ : Side δ d m R' R'') : Side δ (c ++ d) (n + m) R R'' := by
  induction c generalizing n R with
  | nil => obtain ⟨rfl, rfl⟩ := h₁; rw [Nat.zero_add]; exact h₂
  | cons x c ih => obtain ⟨a, b, S, rfl, hx, hr⟩ := h₁; exact ⟨a, _, S, Nat.add_assoc .., hx, ih hr⟩

theorem Side.split {c d : List (Letter Q)} {n : Nat} {R R'' : Tape} (h : Side δ (c ++ d) n R R'') :
    ∃ a b R', n = a + b ∧ Side δ c a R R' ∧ Side δ d b R' R'' := by
  induction c generalizing n R with
  | nil => exact ⟨0, n, R, (Nat.zero_add n).symm, ⟨rfl, rfl⟩, h⟩
  | cons x c ih =>
    obtain ⟨a, b, S, rfl, hx, hr⟩ := h
    obtain ⟨a', b', R', rfl, h1, h2⟩ := ih hr
    exact ⟨a + a', b', R', (Nat.add_assoc ..).symm, ⟨a, a', S, rfl, hx, h1⟩, h2⟩

/-- In front of any half tape that answers `o`, the block `b` answers `i` and becomes `b'`; one more step per letter. -/
def Seg (i o : List (Letter Q)) (b b' : List Bool) : Prop :=
  ∀ n R R', Side δ o n R R' → Side δ i (n + i.length) (app b R) (app b' R')

theorem Seg.nil (b : List Bool) : Seg δ [] [] b b := by
  rintro n R R' ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem Seg.comp {i₁ o₁ i₂ o₂ : List (Letter Q)} {b₁ b₂ b₃ : List Bool} (h₁ : Seg δ i₁ o₁ b₁ b₂)
    (h₂ : Seg δ i₂ o₂ b₂ b₃) : Seg δ (i₁ ++ i₂) (o₁ ++ o₂) b₁ b₃ := by
  intro n R R'' h
  obtain ⟨a, b, R', rfl, ha, hb⟩ := Side.split δ h
  rw [List.length_append, show a + b + (i₁.length + i₂.length) = a + i₁.length + (b + i₂.length) by omega]
  exact Side.append δ (h₁ _ _ _ ha) (h₂ _ _ _ hb)

theorem Seg.pow {i o : List (Letter Q)} {b : List Bool} (h : Seg δ i o b b) (m : Nat) :
    Seg δ (copies m i) (copies m o) b b := by
  induction m with
  | zero => exact Seg.nil δ b
  | succ m ih => exact Seg.comp δ h ih
end

section
variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q))

/-! ## One letter into a block -/

/-- The head on the last cell of the block (`y`, the cells `lb` left of it, nearest first) in state `a` runs inside the
block and leaves it on the right in state `q` with the cells as they were. -/
def back (lb₀ : List Bool) (q : Q) : Nat → List Bool → List Bool → Q → Bool
  | 0, _, _, _ => false
  | _ + 1, lb, [], p => p = q ∧ lb = lb₀
  | f + 1, lb, c :: rb, p =>
    match δ p c with
    | none => false
    | some (w, .R, p') => back lb₀ q f (w :: lb) rb p'
    | some (w, .L, p') =>
      match lb with
      | [] => false
      | x :: lb' => back lb₀ q f lb' (x :: w :: rb) p'

/-- Coming back in state `a` (if any) means entering again in state `q` with the block as it was. -/
def again? (y : Bool) (lb : List Bool) (q : Q) : Option Q → Bool
  | none => true
  | some a => back δ (y :: lb) q 200 lb [y] a

/-- The run inside the block from cells `lb` left of the head (nearest first) and `rb` from the head on, with the letters
`out` answered behind the block, until the head leaves on the left: the block, the state, the letters left. -/
def sim : Nat → List Bool → List Bool → Q → List (Letter Q) → Option (List Bool × Q × List (Letter Q))
  | 0, _, _, _, _ => none
  | f + 1, lb, c :: rb, q, out =>
    match δ q c with
    | none => none
    | some (w, .R, q') => sim f (w :: lb) rb q' out
    | some (w, .L, q') =>
      match lb with
      | [] => some (w :: rb, q', out)
      | x :: lb' => sim f lb' (x :: w :: rb) q' out
  | _ + 1, _, [], _, [] => none
  | _ + 1, [], [], _, _ :: _ => none
  | f + 1, y :: lb, [], q, x :: out =>
    if x.q = q ∧ again? δ y lb q x.a = true then
      sim f lb [y] x.r out
    else none

theorem back_sound (lb₀ : List Bool) (q : Q) (f : Nat) (lb rb : List Bool) (p : Q) (h : back δ lb₀ q f lb rb p = true)
    (L R : Tape) : ∃ k, steps δ k ⟨app lb L, app rb R, p⟩ = some ⟨app lb₀ L, R, q⟩ := by
  induction f generalizing lb rb p with
  | zero => simp [back] at h
  | succ f ih =>
    cases rb with
    | nil => simp only [back, decide_eq_true_eq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨0, rfl⟩
    | cons c rb =>
      rw [back] at h
      split at h
      · cases h
      · next w p' e =>
        obtain ⟨k, hk⟩ := ih _ _ _ h
        exact ⟨k + 1, by rw [steps_succ_of_step δ k (c' := ⟨app (w :: lb) L, app rb R, p'⟩) (by simp [step, e])]; exact hk⟩
      · next w p' e =>
        split at h
        · cases h
        · next x lb' =>
          obtain ⟨k, hk⟩ := ih _ _ _ h
          exact ⟨k + 1, by
            rw [steps_succ_of_step δ k (c' := ⟨app lb' L, app (x :: w :: rb) R, p'⟩) (by simp [step, e])]; exact hk⟩

theorem again_run (lb : List Bool) (y : Bool) (q a r : Q) (hb : back δ (y :: lb) q 200 lb [y] a = true) (L : Tape)
    (m n : Nat) (R R' : Tape) (h : Again δ q a r m n R R') :
    ∃ k, n ≤ k ∧ steps δ k ⟨app (y :: lb) L, R, q⟩ = some ⟨app lb L, app [y] R', r⟩ := by
  induction m generalizing n R with
  | zero => obtain ⟨k, hk, e⟩ := h (app (y :: lb) L); exact ⟨k, hk, e⟩
  | succ m ih =>
    obtain ⟨n₁, n₂, R₁, hn, h1, h2⟩ := h
    obtain ⟨k1, hk1, e1⟩ := h1 (app (y :: lb) L)
    obtain ⟨k2, e2⟩ := back_sound δ _ _ _ _ _ _ hb L R₁
    obtain ⟨k3, hk3, e3⟩ := ih _ _ h2
    exact ⟨k1 + (k2 + k3), by omega, steps_seq δ e1 (steps_seq δ e2 e3)⟩

theorem sim_sound (f : Nat) (lb rb : List Bool) (q : Q) (out : List (Letter Q)) (b : List Bool) (r : Q)
    (rem : List (Letter Q)) (h : sim δ f lb rb q out = some (b, r, rem)) :
    ∃ used, out = used ++ rem ∧ ∀ n R R', Side δ used n R R' → ∀ L, ∃ k, n + 1 ≤ k ∧
      steps δ k ⟨app lb L, app rb R, q⟩ = some ⟨tail L, cons (L 0) (app b R'), r⟩ := by
  induction f generalizing lb rb q out with
  | zero => simp [sim] at h
  | succ f ih =>
    cases rb with
    | cons c rb =>
      rw [sim] at h
      split at h
      · cases h
      · next w q' e =>
        obtain ⟨used, hu, hs⟩ := ih _ _ _ _ h
        refine ⟨used, hu, fun n R R' hd L => ?_⟩
        obtain ⟨k, hk, e2⟩ := hs n R R' hd L
        exact ⟨k + 1, by omega, by
          rw [steps_succ_of_step δ k (c' := ⟨app (w :: lb) L, app rb R, q'⟩) (by simp [step, e])]; exact e2⟩
      · next w q' e =>
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨[], rfl, ?_⟩
          rintro n R R' ⟨rfl, rfl⟩ L
          exact ⟨1, by omega, by
            rw [steps_succ_of_step δ 0 (c' := ⟨tail L, cons (L 0) (app (w :: rb) R'), q'⟩) (by simp [step, e])]
            rfl⟩
        · next x lb' =>
          obtain ⟨used, hu, hs⟩ := ih _ _ _ _ h
          refine ⟨used, hu, fun n R R' hd L => ?_⟩
          obtain ⟨k, hk, e2⟩ := hs n R R' hd L
          exact ⟨k + 1, by omega, by
            rw [steps_succ_of_step δ k (c' := ⟨app lb' L, app (x :: w :: rb) R, q'⟩) (by simp [step, e])]
            exact e2⟩
    | nil =>
      cases out with
      | nil => simp [sim] at h
      | cons x out =>
        cases lb with
        | nil => simp [sim] at h
        | cons y lb =>
          rw [sim] at h
          split at h
          · next hc =>
            obtain ⟨hq, ha⟩ := hc
            obtain ⟨used, hu, hs⟩ := ih _ _ _ _ h
            refine ⟨x :: used, by rw [hu]; rfl, ?_⟩
            rintro n R R'' ⟨n1, n2, R', rfl, hx, hd⟩ L
            obtain ⟨k2, hk2, e2⟩ := hs n2 R' R'' hd L
            have h1 : ∃ k, n1 ≤ k ∧ steps δ k ⟨app (y :: lb) L, R, q⟩ = some ⟨app lb L, app [y] R', x.r⟩ := by
              obtain ⟨xq, xa, xr⟩ := x
              simp only at hq
              subst hq
              cases xa with
              | none => exact hx (app (y :: lb) L)
              | some a => obtain ⟨m, hm⟩ := hx; exact again_run δ lb y xq a xr ha L m n1 R R' hm
            obtain ⟨k1, hk1, e1⟩ := h1
            exact ⟨k1 + k2, by omega, steps_seq δ e1 e2⟩
          · simp at h

/-- One letter into the block. -/
def letter (x : Letter Q) : Nat → List Bool → List (Letter Q) → Option (List Bool × List (Letter Q))
  | 0, _, _ => none
  | f + 1, b, out =>
    match sim δ 1000 [] b x.q out with
    | none => none
    | some (b', r, rem) =>
      if r = x.r then some (b', rem) else if x.a = some r then letter x f b' rem else none

omit [DecidableEq Q] in
theorem Visit.mono {n m : Nat} {s r : Q} {R R' : Tape} (h : Visit δ n s r R R') (hm : m ≤ n) : Visit δ m s r R R' :=
  fun L => let ⟨k, hk, e⟩ := h L; ⟨k, Nat.le_trans hm hk, e⟩

theorem letter_sound (x : Letter Q) (f : Nat) (b : List Bool) (out : List (Letter Q)) (b' : List Bool)
    (rem : List (Letter Q)) (h : letter δ x f b out = some (b', rem)) :
    ∃ used, out = used ++ rem ∧ ∀ n R R', Side δ used n R R' → Ans δ x (n + 1) (app b R) (app b' R') := by
  induction f generalizing b out with
  | zero => simp [letter] at h
  | succ f ih =>
    rw [letter] at h
    split at h
    · cases h
    · next b₁ r rem₁ e =>
      obtain ⟨used, hu, hs⟩ := sim_sound δ _ _ _ _ _ _ _ _ e
      split at h
      · next hr =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨used, hu, fun n R R' hd => ?_⟩
        have hv : Visit δ (n + 1) x.q x.r (app b R) (app b₁ R') := by rw [← hr]; exact hs n R R' hd
        unfold Ans
        split
        · exact hv
        · exact ⟨0, hv⟩
      · split at h
        · next ha =>
          obtain ⟨used', hu', hs'⟩ := ih _ _ h
          refine ⟨used ++ used', by rw [hu, hu', List.append_assoc], fun n R R'' hd => ?_⟩
          obtain ⟨n1, n2, R', rfl, h1, h2⟩ := Side.split δ hd
          have hv : Visit δ (n1 + 1) x.q r (app b R) (app b₁ R') := hs n1 R R' h1
          have h3 := hs' n2 R' R'' h2
          unfold Ans at h3 ⊢
          rw [ha] at h3 ⊢
          obtain ⟨m, hm⟩ := h3
          exact ⟨m + 1, n1 + 1, n2 + 1, _, by omega, hv, hm⟩
        · cases h

/-- A word of letters into the block, answered behind it by exactly the letters `out`. -/
def word : List (Letter Q) → List Bool → List (Letter Q) → Option (List Bool)
  | [], b, [] => some b
  | [], _, _ :: _ => none
  | x :: u, b, out =>
    match letter δ x 60 b out with
    | none => none
    | some (b', rem) => word u b' rem

theorem word_sound (u : List (Letter Q)) (b : List Bool) (out : List (Letter Q)) (b' : List Bool)
    (h : word δ u b out = some b') : Seg δ u out b b' := by
  induction u generalizing b out with
  | nil =>
    cases out with
    | nil => simp only [word, Option.some.injEq] at h; subst h; exact Seg.nil δ b
    | cons y out => simp [word] at h
  | cons x u ih =>
    rw [word] at h
    split at h
    · cases h
    · next b₁ rem e =>
      obtain ⟨used, hu, hs⟩ := letter_sound δ x _ _ _ _ _ e
      have h1 : Seg δ [x] used b b₁ := fun n R R' hd => ⟨n + 1, 0, _, rfl, hs n R R' hd, rfl, rfl⟩
      rw [hu]
      exact Seg.comp δ h1 (ih _ _ h)

/-! ## Repeated words -/

omit [DecidableEq Q] in
theorem copies_add {α : Type} (a b : Nat) (w : List α) : copies (a + b) w = copies a w ++ copies b w := by
  induction a with
  | zero => simp [copies]
  | succ a ih => rw [Nat.add_right_comm, copies, copies, ih, List.append_assoc]

theorem copies_mul {α : Type} (k m : Nat) (w : List α) : copies m (copies k w) = copies (k * m) w := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies, ih, Nat.mul_succ, Nat.add_comm, copies_add]

theorem copies_one {α : Type} (w : List α) : copies 1 w = w := by simp [copies]

theorem copies_nil {α : Type} (n : Nat) : copies n ([] : List α) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, ih]; rfl

theorem copies_length {α : Type} (n : Nat) (w : List α) : (copies n w).length = n * w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- The letters of the runs. -/
def den : Runs Q → List (Letter Q)
  | [] => []
  | (w, n) :: s => copies n w ++ den s

/-- The letters of the runs, last run first. -/
def denR : Runs Q → List (Letter Q)
  | [] => []
  | (w, n) :: s => denR s ++ copies n w

omit [DecidableEq Q] in
theorem den_append (s t : Runs Q) : den (s ++ t) = den s ++ den t := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [List.cons_append, den, ih, List.append_assoc]

omit [DecidableEq Q] in
theorem den_reverse (s : Runs Q) : den s.reverse = denR s := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [List.reverse_cons, den_append, ih, den, denR, List.append_nil]

theorem push_sound (f : Nat) (s : Runs Q) (v : List (Letter Q)) (m : Nat) :
    denR (push f s v m) = denR s ++ copies m v := by
  induction f generalizing s v m with
  | zero => rfl
  | succ f ih =>
    unfold push
    split
    · next h =>
      rcases h with rfl | rfl
      · rw [copies_nil, List.append_nil]
      · simp [copies]
    · simp only
      split
      · next h => rw [ih, ← copies_mul, h.2]
      · split
        · next h => obtain ⟨rfl, _⟩ := h; rw [ih, ih, copies_one, copies_one, copies_one, List.append_assoc, List.take_append_drop]
        · split
          · rfl
          · next w n s' =>
            split
            · next h => subst h; simp only [denR, List.append_assoc, copies_add]
            · split
              · next h =>
                obtain ⟨rfl, rfl, _⟩ := h
                split
                · simp only [denR, copies_one, List.append_assoc]
                · split
                  · next hc =>
                    have hd : denR ((w, 1) :: s') ++ copies 1 v = denR s' ++ (w ++ v) := by
                      simp only [denR, copies_one, List.append_assoc]
                    rw [hd]
                    split
                    · next hp =>
                      rw [hp, List.nil_append] at hc
                      rw [ih]
                      conv => rhs; rw [← hc]
                      simp only [copies, List.append_nil]
                    · rw [ih, ih, List.append_assoc]
                      conv => rhs; rw [← hc]
                      simp only [copies, List.append_nil]
                  · simp only [denR, copies_one, List.append_assoc]
              · split
                · next h =>
                  obtain ⟨rfl, _, hw⟩ := h
                  rw [ih]
                  simp only [denR, copies_one, copies_add, List.append_assoc]
                  congr 2
                  conv => rhs; rw [← List.take_append_drop w.length v]
                  rw [hw]
                · split
                  · next h =>
                    obtain ⟨rfl, _, _⟩ := h
                    split
                    · next hp =>
                      split
                      · next he =>
                        rw [he, List.nil_append] at hp
                        simp only [denR, copies_one, hp, copies_add, Nat.add_comm m 1, List.append_assoc]
                      · simp only [denR, copies_one, Nat.add_comm m 1, copies_add, List.append_assoc]
                        conv => rhs; rw [← hp]
                        simp only [List.append_assoc]
                    · rfl
                  · rfl

/-! ## A dialogue through a block -/

/-- `g` copies of the first word of the input give `v`; this `m` times. -/
structure Step (Q : Type) where
  g : Nat
  v : List (Letter Q)
  m : Nat

/-- The block `b` with the input `I`, step by step; the output is collected in `O`, last run first. -/
def block : List (Step Q) → List Bool → Runs Q → Runs Q → Option (List Bool × Runs Q)
  | [], b, [], O => some (b, O)
  | p :: ps, b, (w, n) :: I, O =>
    if p.g * p.m ≤ n then
      match word δ (copies p.g w) b p.v with
      | none => none
      | some b' =>
        if p.m = 1 ∨ b' = b then
          block ps b' (if p.g * p.m = n then I else (w, n - p.g * p.m) :: I) (push 1000 O p.v p.m)
        else none
    else none
  | _, _, _, _ => none

theorem block_sound (ps : List (Step Q)) (b : List Bool) (I O : Runs Q) (b' : List Bool) (O' : Runs Q)
    (h : block δ ps b I O = some (b', O')) : ∃ o, denR O' = denR O ++ o ∧ Seg δ (den I) o b b' := by
  induction ps generalizing b I O with
  | nil =>
    cases I with
    | nil =>
      simp only [block, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], (List.append_nil _).symm, Seg.nil δ b⟩
    | cons x I => simp [block] at h
  | cons p ps ih =>
    cases I with
    | nil => simp [block] at h
    | cons x I =>
      obtain ⟨w, n⟩ := x
      rw [block] at h
      split at h
      · next hn =>
        split at h
        · cases h
        · next b₁ e =>
          split at h
          · next hb =>
            obtain ⟨o, h1, h2⟩ := ih _ _ _ h
            have hs : Seg δ (copies p.m (copies p.g w)) (copies p.m p.v) b b₁ := by
              have h0 := word_sound δ _ _ _ _ e
              rcases hb with hb | hb
              · rw [hb, copies_one, copies_one]; exact h0
              · rw [hb] at h0 ⊢; exact Seg.pow δ h0 _
            refine ⟨copies p.m p.v ++ o, by rw [h1, push_sound, List.append_assoc], ?_⟩
            have hd : den ((w, n) :: I) =
                copies p.m (copies p.g w) ++ den (if p.g * p.m = n then I else (w, n - p.g * p.m) :: I) := by
              rw [copies_mul]
              split
              · next hq => rw [← hq]; rfl
              · rw [den, den, ← List.append_assoc, ← copies_add, Nat.add_sub_cancel' hn]
            rw [hd]
            exact Seg.comp δ hs h2
          · cases h
      · cases h

/-! ## A dialogue through a tape -/

/-- The size of the largest number of repetitions. -/
def size : Runs Q → Nat → Nat
  | [], M => M
  | (w, n) :: s, M => size s (if w = [] then M else max M n.log2)

omit [DecidableEq Q] in
theorem size_le (s : Runs Q) (M C : Nat) (h : 2 ^ M ≤ C + 1) (hs : (den s).length ≤ C) : 2 ^ size s M ≤ C + 1 := by
  induction s generalizing M with
  | nil => exact h
  | cons x s ih =>
    obtain ⟨w, n⟩ := x
    rw [den, List.length_append, copies_length] at hs
    refine ih _ ?_ (by omega)
    split
    · exact h
    · next hw =>
      rcases Nat.le_total M n.log2 with h1 | h1
      · rw [Nat.max_eq_right h1]
        by_cases h0 : n = 0
        · rw [h0]; simp
        · have := Nat.log2_self_le h0
          have hl : 0 < w.length := List.length_pos_iff.2 hw
          have := Nat.le_mul_of_pos_right n hl
          omega
      · rw [Nat.max_eq_left h1]; exact h

/-- The cells of the blocks. -/
def flat : List (List Bool) → List Bool
  | [] => []
  | b :: T => b ++ flat T

theorem app_blank (k : Nat) : app (List.replicate k false) blank = blank := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

/-- The dialogue `I` through the blocks `T` and then blank blocks `z`, with the steps `P` proposed for each block; `acc`
collects the new cells, last first, and `M` the size of the largest number of repetitions. -/
def chain (z : List Bool) : List (List (Step Q)) → List (List Bool) → Runs Q → List Bool → Nat → Option (List Bool × Nat)
  | _, T, [], acc, M => some ((flat T).reverseAux acc, M)
  | [], _, _ :: _, _, _ => none
  | ps :: P, [], r :: I, acc, M =>
    match block δ ps z (r :: I) [] with
    | none => none
    | some (b', O) => chain z P [] O.reverse (b'.reverseAux acc) (size O M)
  | ps :: P, b :: T, r :: I, acc, M =>
    match block δ ps b (r :: I) [] with
    | none => none
    | some (b', O) => chain z P T O.reverse (b'.reverseAux acc) (size O M)

omit [DecidableEq Q] in
theorem den_length_reverse (O : Runs Q) : (den O.reverse).length = (den O).length := by
  induction O with
  | nil => rfl
  | cons x O ih => rw [List.reverse_cons, den_append, List.length_append, ih]; simp [den]; omega

omit [DecidableEq Q] in
theorem Side.length_le (d : List (Letter Q)) (b b' : List Bool) (o : List (Letter Q)) (h : Seg δ d o b b') (n : Nat)
    (R R' : Tape) (hs : Side δ o n R R') : ∃ c, n ≤ c ∧ d.length ≤ c ∧ Side δ d c (app b R) (app b' R') :=
  ⟨n + d.length, by omega, by omega, h n R R' hs⟩

theorem chain_sound (k : Nat) (P : List (List (Step Q))) (T : List (List Bool)) (I : Runs Q) (acc : List Bool) (M : Nat)
    (res : List Bool) (M' : Nat) (h : chain δ (List.replicate k false) P T I acc M = some (res, M')) :
    ∃ c w, Side δ (den I) c (app (flat T) blank) (app w blank) ∧ res = w.reverse ++ acc ∧ (den I).length ≤ c ∧
      ∀ C, c ≤ C → 2 ^ M ≤ C + 1 → 2 ^ M' ≤ C + 1 := by
  induction P generalizing T I acc M with
  | nil =>
    cases I with
    | nil =>
      simp only [chain, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, flat T, ⟨rfl, rfl⟩, by simp [List.reverseAux_eq], Nat.le_refl _, fun _ _ h => h⟩
    | cons r I => cases T <;> simp [chain] at h
  | cons ps P ih =>
    cases I with
    | nil =>
      simp only [chain, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, flat T, ⟨rfl, rfl⟩, by simp [List.reverseAux_eq], Nat.le_refl _, fun _ _ h => h⟩
    | cons r I =>
      have key : ∀ (b : List Bool) (T' : List (List Bool)),
          (match block δ ps b (r :: I) [] with
            | none => none
            | some (b', O) => chain δ (List.replicate k false) P T' O.reverse (b'.reverseAux acc) (size O M)) = some (res, M') →
          ∃ c w, Side δ (den (r :: I)) c (app b (app (flat T') blank)) (app w blank) ∧ res = w.reverse ++ acc ∧
            (den (r :: I)).length ≤ c ∧ ∀ C, c ≤ C → 2 ^ M ≤ C + 1 → 2 ^ M' ≤ C + 1 := by
        intro b T' h
        split at h
        · cases h
        · next b' O e =>
          obtain ⟨o, h1, h2⟩ := block_sound δ _ _ _ _ _ _ e
          obtain ⟨c, w, g1, g2, g3, g4⟩ := ih _ _ _ _ h
          rw [denR, List.nil_append] at h1
          rw [den_reverse, h1] at g1
          obtain ⟨c', c1, c2, c3⟩ := Side.length_le δ _ _ _ _ h2 _ _ _ g1
          refine ⟨c', b' ++ w, ?_, ?_, c2, fun C hC hM => g4 C (by omega) (size_le O M C hM ?_)⟩
          · rw [← app_app]; exact c3
          · rw [g2, List.reverseAux_eq, List.reverse_append, List.append_assoc]
          · rw [den_length_reverse] at g3; omega
      cases T with
      | nil =>
        obtain ⟨c, w, g⟩ := key (List.replicate k false) [] h
        refine ⟨c, w, ?_, g.2⟩
        have g1 := g.1
        simp only [flat, app_nil, app_blank] at g1 ⊢
        exact g1
      | cons b T =>
        obtain ⟨c, w, g⟩ := key b T h
        refine ⟨c, w, ?_, g.2⟩
        rw [flat, ← app_app]; exact g.1

/-- A tape cut into blocks of `k` cells. -/
def cut (k : Nat) : Nat → List Bool → List (List Bool)
  | 0, w => [w]
  | _ + 1, [] => []
  | f + 1, w => w.take k :: cut k f (w.drop k)

theorem flat_cut (k f : Nat) (w : List Bool) : flat (cut k f w) = w := by
  induction f generalizing w with
  | zero => simp [cut, flat]
  | succ f ih =>
    cases w with
    | nil => rfl
    | cons a w => rw [cut, flat, ih, List.take_append_drop]; simp

/-- Cells, last first, without the blank ones at the end of the tape. -/
def trim : List Bool → List Bool
  | false :: w => trim w
  | w => w

omit [DecidableEq Q] in
theorem trim_app (w : List Bool) : app (trim w).reverse blank = app w.reverse blank := by
  fun_induction trim w with
  | case1 w ih => rw [ih, List.reverse_cons, ← app_app, app_cons, app_nil, cons_false_blank]
  | case2 w => rfl

/-! ## The other side of the border -/

/-- `k` moves of a left end: the cells `lb` left of the head (nearest first; blank behind), the cells `rb` from the head
to the border, and the letters answered on the right of the border.  A letter counts as one move. -/
def leftRun : Nat → List Bool → List Bool → Q → List (Letter Q) → Option (List Bool × List Bool × Q × List (Letter Q))
  | 0, lb, rb, q, out => some (lb, rb, q, out)
  | f + 1, lb, c :: rb, q, out =>
    match δ q c with
    | none => none
    | some (w, .R, q') => leftRun f (w :: lb) rb q' out
    | some (w, .L, q') =>
      match lb with
      | [] => leftRun f [] (false :: w :: rb) q' out
      | x :: lb' => leftRun f lb' (x :: w :: rb) q' out
  | f + 1, y :: lb, [], q, ⟨xq, none, xr⟩ :: out => if xq = q then leftRun f lb [y] xr out else none
  | _ + 1, _, [], _, _ => none

theorem leftRun_sound (f : Nat) (lb rb : List Bool) (q : Q) (out : List (Letter Q)) (lb' rb' : List Bool) (q' : Q)
    (h : leftRun δ f lb rb q out = some (lb', rb', q', [])) (n : Nat) (R R' : Tape) (hd : Side δ out n R R') :
    ∃ k, n ≤ k ∧ steps δ k ⟨app lb blank, app rb R, q⟩ = some ⟨app lb' blank, app rb' R', q'⟩ := by
  induction f generalizing lb rb q out n R with
  | zero =>
    simp only [leftRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨0, Nat.le_refl _, rfl⟩
  | succ f ih =>
    cases rb with
    | cons c rb =>
      rw [leftRun] at h
      split at h
      · cases h
      · next w p e =>
        obtain ⟨k, hk, e2⟩ := ih _ _ _ _ h _ _ hd
        exact ⟨k + 1, by omega, by
          rw [steps_succ_of_step δ k (c' := ⟨app (w :: lb) blank, app rb R, p⟩) (by simp [step, e])]; exact e2⟩
      · next w p e =>
        split at h
        · obtain ⟨k, hk, e2⟩ := ih _ _ _ _ h _ _ hd
          exact ⟨k + 1, by omega, by
            rw [steps_succ_of_step δ k (c' := ⟨app [] blank, app (false :: w :: rb) R, p⟩)
              (by simp [step, e, tail_blank, blank])]
            exact e2⟩
        · next x lb₁ =>
          obtain ⟨k, hk, e2⟩ := ih _ _ _ _ h _ _ hd
          exact ⟨k + 1, by omega, by
            rw [steps_succ_of_step δ k (c' := ⟨app lb₁ blank, app (x :: w :: rb) R, p⟩) (by simp [step, e])]; exact e2⟩
    | nil =>
      cases lb with
      | nil => simp [leftRun] at h
      | cons y lb =>
        cases out with
        | nil => simp [leftRun] at h
        | cons x out =>
          obtain ⟨xq, xa, xr⟩ := x
          cases xa with
          | some a => simp [leftRun] at h
          | none =>
            rw [leftRun] at h
            split at h
            · next hq =>
              subst hq
              obtain ⟨n1, n2, R1, rfl, hx, hd⟩ := hd
              obtain ⟨k1, hk1, e1⟩ := hx (app (y :: lb) blank)
              obtain ⟨k2, hk2, e2⟩ := ih _ _ _ _ h _ _ hd
              exact ⟨k1 + k2, by omega, steps_seq δ e1 e2⟩
            · cases h

end
end TM.Dlg
