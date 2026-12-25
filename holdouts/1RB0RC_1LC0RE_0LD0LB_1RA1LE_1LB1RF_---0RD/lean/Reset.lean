import Epoch
import ResetRules

/-!
# The reset, and the law from epoch to epoch

`Epoch.lean` ends with the right word used up.  If its last digit has k = 0, the end of the tape turns the head round (this is the
good arrival of `Link.lean`), and it sweeps the left word from right to left.  At the first visit to each element of the
left word (`1`, `0` or a mark `X`) the head is in state B or D on the last cell of the element, and what lies to its right is a right word `w`
that starts on that cell.  Going past the element changes state and word by one of six rules (`estep`, `estep_sound`):

    X    B, 0 u    ->  B, 1 0 1 u
    1    B, 0 u    ->  B, 0 1 u           B, 1 0 1 u  ->  B, 0 0 0 0 u
    0    B, w      ->  D, 0 w
    1    D, w      ->  B, 0 σ(w)
    0    D, w      ->  D, σ(0 w)

with the same map σ as in `Jump.lean`.  Past the last element the next epoch starts.  So an epoch is an explicit partial map
`epoch` on right words, and `epoch_sound` says that both machines follow it.  If the map can be applied for ever, neither machine
halts (`never_halts`); the map is undefined only where a word is too short: a last digit with k > 0 (the bad arrivals), or a σ that meets
the end of the word during the reset.
-/

namespace H145349.Link

open TM

/-! ## Leaving a chain of marks -/

/-- A chain of marks on the left word `B`. -/
def chain (j : Nat) (B : Tape) : Tape := rep j [true, false, true, false, true, true] B

/-- One application of σ from a chain of marks above `B`, when `out` is what the two ways out of a chain leave. -/
theorem leave {B : Tape} {out : Nat → List Bool → Tape → Config}
    (hu : ∀ j k q X, Go 0 (F (rep k [true, true] (chain j B)) (false :: q) X)
      (out j (false :: (List.replicate (k + 2) true ++ q)) X))
    (hd : ∀ j q X, Go 0 (F (chain j B) (true :: false :: true :: q) X)
      (out j (false :: true :: false :: false :: false :: q) X))
    (hs : ∀ j v X, out (j + 1) v X = out j (false :: true :: false :: v) X)
    {n : Nat} {s t : List Bool} (h : It n s t) : n = 1 → ∀ r, s = false :: false :: r → ∀ j X,
      Go 0 (F (chain j B) r X) (out j t X) := by
  induction h with
  | zero s => intro h; cases h
  | @seq a b s t u h1 h2 ih1 ih2 =>
    intro hn r hr j X
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have e := h1.eq_of_zero rfl
      subst e
      exact ih2 (by omega) r hr j X
    · have hb : b = 0 := by omega
      have e := h2.eq_of_zero hb
      subst e
      exact ih1 (by omega) r hr j X
  | r01 r => intro _ r' h; simp at h
  | r000 r =>
    intro _ r' h j X
    simp only [List.cons.injEq, true_and] at h
    subst h
    exact hu j 0 r X
  | one01 q =>
    intro _ r' h j X
    simp only [List.cons.injEq, true_and] at h
    subst h
    exact hd j q X
  | @one00 q v _ ih =>
    intro _ r' h j X
    simp only [List.cons.injEq, true_and] at h
    subst h
    have h1 : Go 0 (F (chain j B) (true :: false :: false :: q) X) (F (chain (j + 1) B) q X) :=
      ⟨8, by omega, push1 (chain j B) (rT q X)⟩
    have h2 := h1.trans (ih rfl q rfl (j + 1) X)
    rwa [hs] at h2
  | @block e u v hv _ =>
    intro _ r' h j X
    simp only [List.cons.injEq, true_and] at h
    subst h
    have hp : 0 < 2 ^ e := Nat.pow_pos (by omega)
    have h1 := hv.claim.1 hp e (e + 1) (2 ^ e) (chain j B) (chain j B) X (by rw [Nat.pow_succ]; omega) (bits_pow e _)
    have e1 : 2 ^ e + (2 ^ e - 1) = 2 ^ (e + 1) - 1 := by rw [Nat.pow_succ]; omega
    rw [e1, bits_full] at h1
    exact (h1.trans (hu j (e + 1) v X)).mono (by omega)

/-! ## The six rules -/

/-- The cells of a right word that starts on the cell before the next one. -/
def cl : List Bool → Tape → Tape
  | [], X => X
  | b :: s, X => cons b (rT s X)

/-- The head on the first cell of `M` going left, in state D (`q = true`) or B, with the word `w` on its right. -/
def At (q : Bool) (M : Tape) (w : List Bool) (X : Tape) : Config :=
  ⟨tail M, cons (M 0) (cl w X), if q then .D else .B⟩

/-- `m` marks `0 1 0` in front of a word. -/
def pads : Nat → List Bool → List Bool
  | 0, t => t
  | m + 1, t => false :: true :: false :: pads m t

theorem pads_succ : ∀ (j : Nat) (v : List Bool), pads (j + 1) v = pads j (false :: true :: false :: v)
  | 0, _ => rfl
  | j + 1, v => by
    show false :: true :: false :: pads (j + 1) v = _
    rw [pads_succ j v]; rfl

theorem rT_pads (X : Tape) : ∀ (j : Nat) (t : List Bool),
    rT (pads j t) X = rep j [true, false, true, true, true, false] (rT t X)
  | 0, _ => rfl
  | j + 1, t => by simp only [pads, rT, rT_pads X j t, rep_succ, app_cons, app_nil]

theorem unwound (j k : Nat) (q : List Bool) (X : Tape) :
    rT (pads j (false :: (List.replicate (k + 2) true ++ q))) X =
      cons true (cons false (cons true (cons true (rep j [true, false, true, false, true, true]
        (rep k [true, true] (cons true (cons true (rT q X)))))))) := by
  have z := rep_rotate j [true, false, true, true] [true, false, true, false, true, true]
    [true, false, true, true, true, false] rfl (rep k [true, true] (cons true (cons true (rT q X))))
  have z2 := rep_app_comm k [true, true] (rT q X)
  simp only [app_cons, app_nil] at z z2
  rw [z, z2, rT_pads]
  simp only [rT, rT_ones, rep_succ, app_cons, app_nil]

theorem dropped (j : Nat) (q : List Bool) (X : Tape) :
    rT (pads j (false :: true :: false :: false :: false :: q)) X =
      cons true (cons false (cons true (cons true (cons true (cons false (rep j [true, false, true, true, true, false]
        (cons true (cons false (cons true (cons false (rT q X)))))))))) ) := by
  have h := pads_succ j (false :: false :: q)
  rw [← h, rT_pads]
  simp only [rT, rep_succ, app_cons, app_nil]

/-- σ on the way up from a 1: state D on the 1 becomes state B on the next element, and a 0 comes in front. -/
theorem up {w t : List Bool} (h : It 1 w t) (M X : Tape) : Go 0 (At true (cons true (cons true M)) w X) (At false M (false :: t) X) := by
  rw [show M = cons (M 0) (tail M) from (cons_head_tail M).symm]
  generalize tail M = N
  rcases h.start rfl with ⟨q, rfl, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨10, by omega, ?_⟩
    cases M 0 <;> rfl
  · have g : ∀ z : Bool, Go 0 (F (chain 0 (cons true (cons false (cons true (cons z N))))) q X)
        (At false (cons z N) (false :: t) X) := by
      intro z
      refine leave (out := fun j t X => At false (cons z N) (false :: pads j t) X) ?_ ?_ ?_ h rfl q rfl 0 X
      · intro j k q X
        refine ⟨8 * j + 4 * k + 12, by omega, ?_⟩
        unfold F chain At
        simp only [cl, unwound, rT]
        cases z
        · exact upUnwind0 j k N (rT q X)
        · exact upUnwind1 j k N (rT q X)
      · intro j q X
        refine ⟨8 * j + 20, by omega, ?_⟩
        unfold F chain At
        simp only [cl, dropped, rT]
        cases z
        · exact upDrop0 j N (rT q X)
        · exact upDrop1 j N (rT q X)
      · intro j v X
        simp only [pads_succ]
    refine Go.trans (n := 0) (m := 0) ⟨6, by omega, ?_⟩ (g (M 0))
    cases M 0 <;> rfl

theorem It.ne_nil {n : Nat} {s t : List Bool} (h : It n s t) : n = 1 → t ≠ [] := by
  induction h with
  | zero => intro h; cases h
  | @seq a b s t u h1 h2 ih1 ih2 =>
    intro hn
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; rw [← h2.eq_of_zero rfl]; exact ih1 (by omega)
    · exact ih2 (by omega)
  | _ => intro _ h; cases h

/-- σ on the way up from a 0: state D stays, and the 0 counts as the first letter of the word. -/
theorem zero {w t : List Bool} (h : It 1 (false :: false :: w) t) (M X : Tape) :
    Go 0 (At true (cons false (cons false M)) (false :: w) X) (At true M t X) := by
  rw [show M = cons (M 0) (tail M) from (cons_head_tail M).symm]
  generalize tail M = N
  have g : ∀ z : Bool, Go 0 (F (chain 0 (cons false (cons z N))) w X) ⟨N, cons z (tail (rT t X)), .D⟩ := by
    intro z
    refine leave (out := fun j t X => ⟨N, cons z (tail (rT (pads j t) X)), .D⟩) ?_ ?_ ?_ h rfl w rfl 0 X
    · intro j k q X
      refine ⟨8 * j + 4 * k + 10, by omega, ?_⟩
      unfold F chain
      simp only [unwound, rT, tail_cons]
      cases z
      · exact zeroUnwind0 j k N (rT q X)
      · exact zeroUnwind1 j k N (rT q X)
    · intro j q X
      refine ⟨8 * j + 18, by omega, ?_⟩
      unfold F chain
      simp only [dropped, rT, tail_cons]
      cases z
      · exact zeroDrop0 j N (rT q X)
      · exact zeroDrop1 j N (rT q X)
    · intro j v X
      simp only [pads_succ]
  have h2 := g (M 0)
  cases t with
  | nil => exact absurd rfl (h.ne_nil rfl)
  | cons b t => exact h2

/-- Past an X. -/
theorem past_x (u : List Bool) (M X : Tape) :
    Go 0 (At false (cons true (cons false (cons true (cons false M)))) (false :: u) X)
      (At false M (true :: false :: true :: u) X) := by
  rw [show M = cons (M 0) (tail M) from (cons_head_tail M).symm]
  generalize tail M = N
  refine ⟨6, by omega, ?_⟩
  cases M 0 <;> rfl

/-- Past a 1, on a word that starts with 0. -/
theorem past_one (u : List Bool) (M X : Tape) :
    Go 0 (At false (cons true (cons true M)) (false :: u) X) (At false M (false :: true :: u) X) := by
  rw [show M = cons (M 0) (tail M) from (cons_head_tail M).symm]
  generalize tail M = N
  refine ⟨4, by omega, ?_⟩
  cases M 0 <;> rfl

/-- Past a 1 that follows an X. -/
theorem past_one_x (u : List Bool) (M X : Tape) :
    Go 0 (At false (cons true (cons true M)) (true :: false :: true :: u) X)
      (At false M (false :: false :: false :: false :: u) X) := by
  rw [show M = cons (M 0) (tail M) from (cons_head_tail M).symm]
  generalize tail M = N
  refine ⟨12, by omega, ?_⟩
  cases M 0 <;> rfl

/-- Past a 0 in state B. -/
theorem past_zero (b : Bool) (u : List Bool) (M X : Tape) :
    Go 0 (At false (cons false (cons false M)) (b :: u) X) (At true M (false :: b :: u) X) := by
  rw [show M = cons (M 0) (tail M) from (cons_head_tail M).symm]
  generalize tail M = N
  refine ⟨2, by omega, ?_⟩
  cases b <;> cases M 0 <;> rfl

/-! ## The sweep -/

/-- An element of the left word: a digit or a mark X. -/
inductive El where
  | b (v : Bool)
  | x

/-- The left word with the elements `l`, nearest first, on blank tape. -/
def elT : List El → Tape
  | [] => blank
  | .b v :: l => cons v (cons v (elT l))
  | .x :: l => cons true (cons false (cons true (cons false (elT l))))

/-- One application of σ (`f` bounds the recursion). -/
def sig (f : Nat) (s : List Bool) : Option (List Bool) := jump f 1 s

/-- Past one element: the state (`true` = D, `false` = B) and the word. -/
def estep (f : Nat) : El → Bool × List Bool → Option (Bool × List Bool)
  | .x, (false, false :: u) => some (false, true :: false :: true :: u)
  | .b true, (false, false :: u) => some (false, false :: true :: u)
  | .b true, (false, true :: false :: true :: u) => some (false, false :: false :: false :: false :: u)
  | .b false, (false, b :: u) => some (true, false :: b :: u)
  | .b true, (true, w) => (sig f w).map (fun t => (false, false :: t))
  | .b false, (true, false :: w) => (sig f (false :: false :: w)).map (fun t => (true, t))
  | _, _ => none

theorem estep_sound {f : Nat} {e : El} {q q' : Bool} {w w' : List Bool} (h : estep f e (q, w) = some (q', w'))
    (l : List El) (X : Tape) : Go 0 (At q (elT (e :: l)) w X) (At q' (elT l) w' X) := by
  unfold estep at h
  split at h
  · rename_i u hq
    cases hq; cases h
    exact past_x u _ X
  · rename_i u hq
    cases hq; cases h
    exact past_one u _ X
  · rename_i u hq
    cases hq; cases h
    exact past_one_x u _ X
  · rename_i b u hq
    cases hq; cases h
    exact past_zero b u _ X
  · rename_i w hq
    cases hq
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    cases h
    exact up (jump_it _ _ _ _ ht) _ X
  · rename_i w hq
    cases hq
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    cases h
    exact zero (jump_it _ _ _ _ ht) _ X
  · cases h

/-- Past all elements. -/
def sweep (f : Nat) : List El → Bool × List Bool → Option (Bool × List Bool)
  | [], c => some c
  | e :: l, c =>
    match estep f e c with
    | none => none
    | some d => sweep f l d

theorem sweep_sound (f : Nat) (X : Tape) : ∀ (l : List El) (q q' : Bool) (w w' : List Bool),
    sweep f l (q, w) = some (q', w') → Go 0 (At q (elT l) w X) (At q' blank w' X)
  | [], q, q', w, w', h => by cases h; exact Go.refl _
  | e :: l, q, q', w, w', h => by
    simp only [sweep] at h
    split at h
    · cases h
    · rename_i d hd
      obtain ⟨q1, w1⟩ := d
      exact (estep_sound hd l X).trans (sweep_sound f X l q1 q' w1 w' h)

/-! ## An epoch -/

/-- The low `w` digits of `V`, lowest first. -/
def bitsE : Nat → Nat → List El → List El
  | 0, _, l => l
  | w + 1, V, l => .b (V % 2 == 1) :: bitsE w (V / 2) l

theorem bitsE_spec : ∀ (w V : Nat) (l : List El), elT (bitsE w V l) = bits w V (elT l)
  | 0, _, _ => rfl
  | w + 1, V, l => by simp only [bitsE, elT, bits, bitsE_spec w]

/-- `out` of `Epoch.lean`, as elements; it goes through the digits from the last one and returns the time too. -/
def outE : List Dig → Dig → List El → List El
  | [], _, l => l
  | ⟨_, 0⟩ :: ds, z, l => outE ds z (.x :: .b true :: l)
  | ⟨_, e + 1⟩ :: ds, z, l => outE ds z (.x :: .b false :: bitsE (e + 1) (2 ^ e + (time ds z - 1) % 2 ^ e) l)

theorem outE_spec : ∀ (ds : List Dig) (z : Dig) (l : List El), elT (outE ds z l) = out ds z (elT l)
  | [], _, _ => rfl
  | ⟨_, 0⟩ :: ds, z, l => by simp only [outE, outE_spec ds z, out, elT, app_cons, app_nil]
  | ⟨_, e + 1⟩ :: ds, z, l => by simp only [outE, outE_spec ds z, out, elT, bitsE_spec, marks, rep_zero]

/-- `time` and `outE` in one pass. -/
def pass : List Dig → Dig → Nat × (List El → List El)
  | [], z => (z.form.val + 1, id)
  | ⟨g, 0⟩ :: ds, z =>
    let p := pass ds z
    (g.val + (4 * (p.1 - 1) + 1), fun l => p.2 (.x :: .b true :: l))
  | ⟨g, e + 1⟩ :: ds, z =>
    let p := pass ds z
    (g.val + (2 * ((p.1 - 1) / 2 ^ e) + 1), fun l => p.2 (.x :: .b false :: bitsE (e + 1) (2 ^ e + (p.1 - 1) % 2 ^ e) l))

theorem pass_spec : ∀ (ds : List Dig) (z : Dig), pass ds z = (time ds z, outE ds z)
  | [], _ => rfl
  | ⟨_, 0⟩ :: ds, z => by simp only [pass, pass_spec ds z, time]; rfl
  | ⟨_, e + 1⟩ :: ds, z => by simp only [pass, pass_spec ds z, time]; rfl

/-- The digits of a word (`f` bounds the recursion). -/
def parse : Nat → List Bool → Option (List Dig × Dig)
  | 0, _ => none
  | f + 1, false :: a :: b :: r =>
    let d : Dig := ⟨if a then (if b then 1 else 3) else (if b then 0 else 2), (lead r).1⟩
    match (lead r).2 with
    | [] => some ([], d)
    | s => (parse f s).map (fun p => (d :: p.1, p.2))
  | _, _ => none

/-- One epoch: from the frame `e | 0 r` (empty left word) to the next such frame.  It gives the next `r` and the number of times the
register is increased, at most the number of steps. -/
def epoch (r : List Bool) : Option (List Bool × Nat) :=
  match parse (r.length + 1) (lead r).2 with
  | none => none
  | some (ds, z) =>
    if word ds z = (lead r).2 ∧ z.k = 0 then
      let p := pass ds z
      let V := 2 ^ (lead r).1 + (p.1 - 1)
      match p.2 (.x :: .b false :: bitsE (V.log2 + 1) V []) with
      | .x :: l =>
        match sweep (4 * r.length + 40) (.x :: l) (false, [false, false, false, false]) with
        | some (false, false :: s) => some (s, p.1)
        | _ => none
      | _ => none
    else none

theorem bits_zero : ∀ w : Nat, bits w 0 blank = blank
  | 0 => rfl
  | w + 1 => by
    show cons false (cons false (bits w 0 blank)) = blank
    rw [bits_zero w, cons_false_blank, cons_false_blank]

theorem bits_wide : ∀ (w j V : Nat), V < 2 ^ w → bits (w + j) V blank = bits w V blank
  | 0, j, V, h => by
    have : V = 0 := by simpa using h
    subst this
    rw [bits_zero, bits_zero]
  | w + 1, j, V, h => by
    have e : w + 1 + j = (w + j) + 1 := by omega
    rw [e]
    simp only [bits]
    rw [bits_wide w j (V / 2) (by rw [Nat.pow_succ] at h; omega)]

/-- The good arrival: the end of the tape turns the head round and the sweep starts, on U's tape and on T's. -/
theorem turnU (M : Tape) : steps 27 (F (cons true (cons false (cons true (cons false M)))) [true] (cons true blank)) =
    some (At false (cons true (cons false (cons true (cons false M)))) [false, false, false, false] (cons true blank)) := by
  have h : steps 27 (F (cons true (cons false (cons true (cons false M)))) [true] (cons true blank)) =
    some (At false (cons true (cons false (cons true (cons false M)))) [false, false, false, false]
      (cons true (tail (tail (tail (tail blank)))))) := rfl
  exact h

theorem turnT (M : Tape) : steps 37 (F (cons true (cons false (cons true (cons false M)))) [true] (cons true xT)) =
    some (At false (cons true (cons false (cons true (cons false M)))) [false, false, false, false] (cons true xT)) := by
  have h : steps 37 (F (cons true (cons false (cons true (cons false M)))) [true] (cons true xT)) =
    some (At false (cons true (cons false (cons true (cons false M)))) [false, false, false, false]
      (cons true (cons true (cons true (tail (tail (tail (tail blank)))))))) := rfl
  exact h

theorem epoch_go {r s : List Bool} {t : Nat} (h : epoch r = some (s, t)) (X : Tape)
    (turn : ∀ M, Go 0 (F (cons true (cons false (cons true (cons false M)))) [true] X)
      (At false (cons true (cons false (cons true (cons false M)))) [false, false, false, false] X)) :
    1 ≤ t ∧ Go t (F blank (false :: r) X) (F blank (false :: s) X) := by
  unfold epoch at h
  split at h
  · cases h
  · rename_i ds z _
    split at h
    · rename_i hw
      obtain ⟨hw, hk⟩ := hw
      simp only [pass_spec] at h
      have ht := time_pos ds z
      split at h
      · rename_i l hl
        split at h
        · rename_i s' hs
          cases h
          refine ⟨ht, ?_⟩
          have hr := lead_spec r
          rw [← hw] at hr
          generalize (lead r).1 = m at hr hl
          have hV := @Nat.lt_log2_self (2 ^ m + (time ds z - 1))
          generalize hW : (2 ^ m + (time ds z - 1)).log2 + 1 = W at hV hl
          have hmW : m + 1 ≤ W := by
            have h1 : 2 ^ m < 2 ^ W := by omega
            have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 h1
            omega
          have hb : bits W (2 ^ m) blank = rep m [false, false] (cons true (cons true blank)) := by
            have e : W = m + 1 + (W - (m + 1)) := by omega
            rw [e, bits_wide _ _ _ (Nat.pow_lt_pow_right (by omega) (by omega)), bits_pow]
          have g1 : Go 1 (F blank (false :: r) X) (F blank (List.replicate (m + 2) true ++ word ds z) X) := by
            refine ⟨10, by omega, ?_⟩
            have h := carry 0 blank (rT r X)
            simp only [rep_zero, cons_false_blank] at h
            have e : List.replicate (m + 2) true ++ word ds z = true :: true :: r := by rw [hr]; rfl
            rw [e]
            exact h
          have g2 := (end_word ds z).claim.1 m W (2 ^ m) blank blank X hV hb
          rw [hk] at g2
          have e2 : out ds z (marks 0 (bits W (2 ^ m + (time ds z - 1)) blank)) = elT (.x :: l) := by
            rw [← hl, outE_spec]
            simp only [elT, bitsE_spec, marks, rep_zero]
          rw [e2] at g2
          have g3 := turn (elT l)
          have g4 := sweep_sound _ X _ _ _ _ _ hs
          have g5 : Go 0 (At false blank (false :: s) X) (F blank (false :: s) X) := by
            have h := past_zero false s blank X
            rw [cons_false_blank, cons_false_blank] at h
            exact h
          exact ((((g1.trans g2).trans g3).trans g4).trans g5).mono (by omega)
        · cases h
      · cases h
    · cases h

/-- **The law from epoch to epoch**, for both machines. -/
theorem epoch_sound {r s : List Bool} {t : Nat} (h : epoch r = some (s, t)) : 1 ≤ t ∧
    Go t (F blank (false :: r) (cons true xT)) (F blank (false :: s) (cons true xT)) ∧
    Go t (F blank (false :: r) (cons true blank)) (F blank (false :: s) (cons true blank)) :=
  ⟨(epoch_go h _ (fun M => ⟨37, by omega, turnT M⟩)).1, (epoch_go h _ (fun M => ⟨37, by omega, turnT M⟩)).2,
    (epoch_go h _ (fun M => ⟨27, by omega, turnU M⟩)).2⟩

/-! ## The run from blank tape -/

/-- `n` epochs, adding up the times. -/
def epochs : Nat → List Bool × Nat → Option (List Bool × Nat)
  | 0, c => some c
  | n + 1, (r, N) =>
    match epoch r with
    | none => none
    | some (s, t) => epochs n (s, N + t)

theorem epochs_sound : ∀ (n : Nat) (r s : List Bool) (N M : Nat), epochs n (r, N) = some (s, M) →
    ∃ m, M = N + m ∧ n ≤ m ∧
      Go m (F blank (false :: r) (cons true xT)) (F blank (false :: s) (cons true xT)) ∧
      Go m (F blank (false :: r) (cons true blank)) (F blank (false :: s) (cons true blank))
  | 0, r, s, N, M, h => by cases h; exact ⟨0, rfl, Nat.le_refl _, Go.refl _, Go.refl _⟩
  | n + 1, r, s, N, M, h => by
    simp only [epochs] at h
    split at h
    · cases h
    · rename_i s1 t h1
      obtain ⟨ht, a, b⟩ := epoch_sound h1
      obtain ⟨m, h2, h3, c, d⟩ := epochs_sound n s1 s (N + t) M h
      exact ⟨t + m, by omega, by omega, a.trans c, b.trans d⟩

/-- The first epoch of the law: T after 54 steps and U after 37. -/
def r0 : List Bool := [false, false, false]

theorem firstT : steps 54 init = some (F blank (false :: r0) (cons true xT)) := by
  have h : fsteps 54 (FCfg.blank .A) = some ⟨[], [false, false, true, false, true, false, true, false, true, false, true, true, true], .D⟩ := by
    decide +kernel
  exact blank_reaches trans h

theorem firstU : steps 37 initU = some (F blank (false :: r0) (cons true blank)) := by
  have h : fsteps 37 (FCfg.blank .D) = some ⟨[], [false, false, true, false, true, false, true, false, true, false, true], .D⟩ := by
    decide +kernel
  exact blank_reaches trans h

/-- `n` epochs that add up to at least `N`. -/
def passes (n N : Nat) : Bool :=
  match epochs n (r0, 0) with
  | none => false
  | some (_, M) => decide (N ≤ M)

theorem runs_of_epochs {n M : Nat} {s : List Bool} (h : epochs n (r0, 0) = some (s, M)) :
    n ≤ M ∧ (∃ c, steps M init = some c) ∧ (∃ c, steps M initU = some c) := by
  obtain ⟨m, h1, h2, ⟨a, ha, hT⟩, ⟨b, hb, hU⟩⟩ := epochs_sound n r0 s 0 M h
  have gT := steps_seq trans firstT hT
  have gU := steps_seq trans firstU hU
  refine ⟨by omega, ?_, ?_⟩
  · have e : 54 + a = M + (54 + a - M) := by omega
    rw [e] at gT; exact steps_le trans gT
  · have e : 37 + b = M + (37 + b - M) := by omega
    rw [e] at gU; exact steps_le trans gU

/-- **If the epoch map never becomes undefined, neither machine halts.** -/
theorem never_halts (h : ∀ n, (epochs n (r0, 0)).isSome) :
    ¬ H145349.HaltsFromBlank ∧ ¬ H158007.HaltsFromBlank := by
  have key : ∀ c0 : Config, (∀ n, ∃ m, n ≤ m ∧ ∃ c, steps m c0 = some c) → ¬ Halts trans c0 := by
    intro c0 hc
    apply not_halts_of_forall
    exact forall_of_unbounded trans (fun m => ∃ c, steps m c0 = some c) hc (fun m h => h)
  have hr : ∀ n, ∃ m, n ≤ m ∧ (∃ c, steps m init = some c) ∧ (∃ c, steps m initU = some c) := by
    intro n
    obtain ⟨⟨s, M⟩, hs⟩ := Option.isSome_iff_exists.1 (h n)
    exact ⟨M, runs_of_epochs hs⟩
  rw [haltsU_iff]
  refine ⟨key _ fun n => ?_, key _ fun n => ?_⟩
  · obtain ⟨m, h1, h2, _⟩ := hr n; exact ⟨m, h1, h2⟩
  · obtain ⟨m, h1, _, h2⟩ := hr n; exact ⟨m, h1, h2⟩

end H145349.Link
