import Machine

/-! # The table 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE as rules on two lists of numbers

In state B, left of the head stand runs of 1s with a single 0 between them, and from the head on runs of `10` with a single 0 behind each:

    ... 0 1^r2 0 1^r1 [B] (10)^k1 0 (10)^k2 0 ...        S = [r1, r2, ...]    V = [k1, k2, ...]

A run may be empty, and behind the end of a list everything is 0, so every tape with finitely many 1s left of the head fits on the left.
`Sk.B S V` is this tape.  `Sk.C S V` is the tape one step after the head has read a 0 in state B: the head goes left over the runs.

`rule` gives the next stage, and `none` in exactly two cases: a pass to the left with an odd run meets a run of exactly two 1s,
or the head reads `10` right of an empty run.  `rule_some` and `rule_none` prove it for all lists, and `halts_iff` that the machine halts
exactly when the rules reach `none`.  All proofs are by the kernel. -/

namespace H40254

open TM

def hd (l : List Nat) : Nat := l.headD 0

/-- Runs of 1s left of the head, read leftwards. -/
def lt : List Nat → Tape
  | [] => blank
  | r :: S => rep r [true] (cons false (lt S))

/-- Runs of `10` from the head on. -/
def rt : List Nat → Tape
  | [] => blank
  | k :: V => rep k [true, false] (cons false (rt V))

theorem lt_eq (S : List Nat) : lt S = rep (hd S) [true] (cons false (lt S.tail)) := by
  cases S with
  | nil => exact cons_false_blank.symm
  | cons r S => rfl

theorem rt_eq (V : List Nat) : rt V = rep (hd V) [true, false] (cons false (rt V.tail)) := by
  cases V with
  | nil => exact cons_false_blank.symm
  | cons r S => rfl

/-- The head on the last cell of `L`, in state C. -/
def LC (L R : Tape) : Config := ⟨tail L, cons (L 0) R, .C⟩

inductive Sk where
  | B (S V : List Nat)
  | C (S V : List Nat)
  deriving DecidableEq, Repr

def Sk.cfg : Sk → Config
  | .B S V => ⟨lt S, rt V, .B⟩
  | .C S V => LC (lt S) (cons false (rt V))

def rule : Sk → Option Sk
  | .B S V =>
    match hd V, hd S with
    | 0, _ => some (.C S V.tail)
    | _ + 1, 0 => none
    | k + 1, m + 1 => some (.B (2 :: m :: S.tail) (k :: V.tail))
  | .C S V =>
    let r := hd S
    let T := S.tail.tail
    if r % 2 = 0 then
      match hd S.tail with
      | 0 => some (.B ((hd T + 1) :: T.tail) (0 :: r / 2 :: V))
      | m + 1 => some (.B ((r + m + 3) :: T) V)
    else
      match hd S.tail with
      | 0 => some (.B ((hd T + r + 3) :: T.tail) V)
      | 1 => some (.C T (0 :: (r + 1) / 2 :: V))
      | 2 => none
      | m + 3 => some (.B (2 :: m :: T) ((r + 1) / 2 :: V))

/-! ## The passes of the head -/

/-- `c` runs to `c'` in at least one step, and in at least `n`. -/
def Adv (n : Nat) (c c' : Config) : Prop := ∃ t, 0 < t ∧ n ≤ t ∧ steps t c = some c'

/-- Leftwards over an even number of 1s. -/
theorem pass_l (j : Nat) (L R : Tape) :
    steps (2 * j) (LC (rep (2 * j) [true] L) R) = some (LC L (rep j [true, false] R)) := by
  induction j generalizing R with
  | zero => rfl
  | succ j ih =>
    have h := ih (app [true, false] R)
    rw [rep_app_comm] at h
    rw [show 2 * (j + 1) = 2 + 2 * j by omega]
    refine steps_seq trans ?_ h
    rw [show 2 + 2 * j = 2 * (j + 1) by omega]; rfl

/-- Rightwards over `(10)^j 0`, which becomes 1s. -/
theorem pass_r (j : Nat) (L R : Tape) :
    ∃ t, steps t ⟨L, rep j [true, false] (cons false R), .A⟩ = some ⟨rep (2 * j + 1) [true] L, R, .B⟩ := by
  induction j generalizing L with
  | zero => exact ⟨1, rfl⟩
  | succ j ih =>
    obtain ⟨t, h⟩ := ih (app [true, true] L)
    refine ⟨2 + t, steps_seq trans (show steps 2 ⟨L, rep (j + 1) [true, false] (cons false R), .A⟩ =
      some ⟨app [true, true] L, rep j [true, false] (cons false R), .A⟩ from rfl) (h.trans ?_)⟩
    rw [show app [true, true] L = rep 2 [true] L from rfl, ← rep_add, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega]

theorem rep_ones (a b : Nat) (X : Tape) : rep a [true] (rep b [true] X) = rep (a + b) [true] X := (rep_add a b _ X).symm

theorem rep_c (a : Nat) (X : Tape) : rep a [true] (cons true X) = rep (a + 1) [true] X := rep_app_comm a [true] X

theorem adv_l {j : Nat} {L R : Tape} {n : Nat} {c : Config} (hn : 0 < n)
    (h : steps n (LC L (rep j [true, false] R)) = some c) : Adv (2 * j + 1) (LC (rep (2 * j) [true] L) R) c :=
  ⟨2 * j + n, by omega, by omega, steps_seq trans (pass_l j L R) h⟩

theorem adv_le {j : Nat} {c c' : Config} (h : Adv (2 * j + 1) c c') {n : Nat} (hn : n ≤ 2 * j + 1 := by omega) : Adv n c c' := by
  obtain ⟨t, h0, h1, h2⟩ := h
  exact ⟨t, h0, by omega, h2⟩

/-! ## The rules -/

/-- A lower bound for the steps of a rule: the head goes over the first run of 1s. -/
def cost : Sk → Nat
  | .B _ _ => 1
  | .C S _ => hd S

/-- **Every rule, for all lists.** -/
theorem rule_some {s s' : Sk} (h : rule s = some s') : Adv (cost s) s.cfg s'.cfg := by
  cases s with
  | B S V =>
    simp only [rule] at h
    show Adv 1 ⟨lt S, rt V, .B⟩ _
    split at h
    · next _ h0 =>
      cases h; rw [rt_eq V, h0]; exact ⟨1, by decide, by decide, rfl⟩
    · cases h
    · next k m hk hm =>
      cases h; rw [rt_eq V, hk, lt_eq S, hm]; exact ⟨4, by decide, by decide, rfl⟩
  | C S V =>
    simp only [rule] at h
    show Adv (hd S) (LC (lt S) (cons false (rt V))) _
    rw [lt_eq S, lt_eq S.tail]
    generalize hr : hd S = r at h ⊢
    generalize S.tail.tail = T at h ⊢
    split at h
    · obtain ⟨j, rfl⟩ : ∃ j, r = 2 * j := ⟨r / 2, by omega⟩
      rw [show 2 * j / 2 = j by omega] at h
      split at h
      · next h2 =>
        cases h; rw [h2, lt_eq T]
        exact adv_le <| adv_l (n := 2) (by decide) rfl
      · next m h2 =>
        cases h; rw [h2]
        obtain ⟨t, h1⟩ := pass_r j (cons true (cons true (rep m [true] (cons false (lt T))))) (rt V)
        refine adv_le <| adv_l (n := 3 + t) (by omega) (steps_seq trans rfl (h1.trans ?_))
        show some _ = some (Cfg.mk _ _ _)
        rw [rep_c, rep_c, rep_ones, show 2 * j + 1 + 1 + 1 + m = 2 * j + m + 3 by omega]
        rfl
    · obtain ⟨j, rfl⟩ : ∃ j, r = 2 * j + 1 := ⟨r / 2, by omega⟩
      rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega] at h
      rw [← rep_c]
      split at h
      · next h2 =>
        cases h; rw [h2, lt_eq T]
        obtain ⟨t, h1⟩ := pass_r (j + 1) (cons true (rep (hd T) [true] (cons false (lt T.tail)))) (rt V)
        refine adv_le <| adv_l (n := 3 + t) (by omega) (steps_seq trans rfl (h1.trans ?_))
        show some _ = some (Cfg.mk _ _ _)
        rw [rep_c, rep_ones, show 2 * (j + 1) + 1 + 1 + hd T = hd T + (2 * j + 1) + 3 by omega]
        rfl
      · next h2 => cases h; rw [h2]; exact adv_le <| adv_l (n := 4) (by decide) rfl
      · cases h
      · next m h2 => cases h; rw [h2]; exact adv_le <| adv_l (n := 7) (by decide) rfl

/-- **Where there is no rule, the machine halts.** -/
theorem rule_none {s : Sk} (h : rule s = none) : Halts trans s.cfg := by
  cases s with
  | B S V =>
    simp only [rule] at h
    show Halts trans ⟨lt S, rt V, .B⟩
    split at h
    · cases h
    · next k hk hm => rw [rt_eq V, hk, lt_eq S, hm]; exact ⟨1, _, rfl, rfl⟩
    · cases h
  | C S V =>
    simp only [rule] at h
    show Halts trans (LC (lt S) (cons false (rt V)))
    rw [lt_eq S, lt_eq S.tail]
    generalize hd S = r at h ⊢
    split at h
    · split at h <;> cases h
    · obtain ⟨j, rfl⟩ : ∃ j, r = 2 * j + 1 := ⟨r / 2, by omega⟩
      rw [← rep_c]
      split at h
      · cases h
      · cases h
      · next h2 =>
        rw [h2]
        have h1 := pass_l j (cons true (cons false (rep 2 [true] (cons false (lt S.tail.tail))))) (cons false (rt V))
        exact ⟨2 * j + 4, _, steps_seq trans h1 rfl, rfl⟩
      · cases h

/-- `n` rules in a row. -/
def rules : Nat → Sk → Option Sk
  | 0, s => some s
  | n + 1, s => (rule s).bind (rules n)

/-- **The machine halts from a stage exactly when the rules run out from there.** -/
theorem halts_iff (s : Sk) : Halts trans s.cfg ↔ ∃ n, rules n s = none := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hn => ?_
    have hn : ∀ n, rules n s ≠ none := fun n h => hn ⟨n, h⟩
    have key : ∀ n (s : Sk), rules n s ≠ none → ∃ m, n ≤ m ∧ ∃ c, steps m s.cfg = some c := by
      intro n
      induction n with
      | zero => exact fun s _ => ⟨0, Nat.le_refl 0, _, rfl⟩
      | succ n ih =>
        intro s hs
        cases hr : rule s with
        | none => simp [rules, hr] at hs
        | some s' =>
          obtain ⟨m, hm, c, hc⟩ := ih s' (by simpa [rules, hr] using hs)
          obtain ⟨t, ht, _, h1⟩ := rule_some hr
          exact ⟨t + m, by omega, c, steps_seq trans h1 hc⟩
    refine not_halts_of_forall trans (fun n => ?_) hh
    obtain ⟨m, hm, c, hc⟩ := key n s (hn n)
    obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    exact steps_le trans hc
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => cases h
    | succ n ih =>
      cases hr : rule s with
      | none => exact rule_none hr
      | some s' =>
        obtain ⟨t, _, _, h1⟩ := rule_some hr
        exact (halts_iff_of_steps' trans h1).mpr (ih s' (by simpa [rules, hr] using h))

/-! ## The two holdouts with this table -/

/-- **1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE halts from blank tape exactly when the rules run out from the lists [1] and [].** -/
theorem halts_blank_iff : HaltsFromBlank ↔ ∃ n, rules n (.B [1] []) = none :=
  (halts_iff_of_steps' trans (show steps 1 init = some (Sk.cfg (.B [1] [])) by
    show some _ = some (Cfg.mk _ _ _)
    rw [show lt [1] = cons true (cons false blank) from rfl, cons_false_blank]; rfl)).trans (halts_iff _)

/-- The table of 1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA: this one with other names of the states, started in our state E. -/
def sis : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .L, .C)
  | .B, false => some (true, .R, .C) | .B, true => some (true, .R, .A)
  | .C, false => some (false, .L, .D) | .C, true => some (false, .L, .F)
  | .D, false => some (false, .L, .B) | .D, true => some (false, .L, .E)
  | .E, false => some (true, .L, .A) | .E, true => some (true, .L, .D)
  | .F, false => none | .F, true => some (false, .R, .A)

/-- Our name of a state of `sis`. -/
def nm : St → St
  | .A => .E | .B => .A | .C => .B | .D => .C | .E => .D | .F => .F

def ren (c : Config) : Config := ⟨c.l, c.r, nm c.st⟩

theorem ren_step (c : Config) : step (ren c) = (TM.step sis c).map ren := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h : r 0 <;> simp [step, TM.step, ren, nm, trans, sis, h]

theorem ren_steps (n : Nat) (c : Config) : steps n (ren c) = (TM.steps sis n c).map ren := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h := ren_step c
    cases hs : TM.step sis c with
    | none => simp [steps, TM.steps, show TM.step trans (ren c) = _ from h, hs]
    | some d => simpa [steps, TM.steps, show TM.step trans (ren c) = _ from h, hs] using ih d

theorem ren_halts (c : Config) : TM.Halts sis c ↔ Halts trans (ren c) := by
  constructor
  · rintro ⟨n, d, h, hd⟩
    exact ⟨n, ren d, by rw [show TM.steps trans n (ren c) = _ from ren_steps n c, h]; rfl,
      by rw [show TM.step trans (ren d) = _ from ren_step d, hd]; rfl⟩
  · rintro ⟨n, d, h, hd⟩
    rw [show TM.steps trans n (ren c) = _ from ren_steps n c] at h
    cases hs : TM.steps sis n c with
    | none => simp [hs] at h
    | some e =>
      obtain rfl : ren e = d := by simpa [hs] using h
      rw [show TM.step trans (ren e) = _ from ren_step e] at hd
      exact ⟨n, e, hs, by cases he : TM.step sis e with
        | none => rfl
        | some f => simp [he] at hd⟩

/-- **1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA halts from blank tape exactly when the rules run out from the lists [2] and [].** -/
theorem halts_sister_iff : TM.Halts sis (blankCfg .A) ↔ ∃ n, rules n (.B [2] []) = none :=
  (ren_halts _).trans ((halts_iff_of_steps' trans (show steps 2 (blankCfg .E) = some (Sk.cfg (.B [2] [])) by
    show some _ = some (Cfg.mk _ _ _)
    rw [show lt [2] = cons true (cons true (cons false blank)) from rfl, cons_false_blank]; rfl)).trans (halts_iff _))

end H40254
