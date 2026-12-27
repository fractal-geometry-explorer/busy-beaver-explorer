import Kin
import TM.PowSieve

/-!
# Many visits at once

Between two events the word of `Visit.lean` is a binary counter: a visit adds 2 to `a0`, turns the leading walls `0` into walls
`1`, the first wall `1` into a wall `0`, and takes one from the gap behind that wall.  `bk m ws` is the word after `m`
such visits, `maxm ws` the number of visits before the next event, and `wfast` a single visit of any kind (the map `wstep`,
in one pass over the word).  `mstep` does the counting visits at once if there are any, else one visit, and adds up a
lower bound for the steps: a visit with `a0` pairs in front takes at least `6 a0` steps.

`mrun_ok`: every such run is a run of the machine.
-/

namespace H18046

open TM

abbrev Ws := List (Bool × Nat)

/-! ## The program -/

/-- The value of a wall as a digit. -/
def dig (s : Bool) : Nat := if s then 0 else 1

/-- The walls after `m` counting visits (`m` carries into the first wall). -/
def bk : Nat → Ws → Ws
  | _, [] => []
  | m, (s, g) :: ws =>
    if m = 0 then (s, g) :: ws else
      let v := dig s + m
      (v % 2 == 0, g - (m + 1 - dig s) / 2) :: bk (v / 2) ws

/-- Whether these visits only count. -/
def bok : Nat → Ws → Bool
  | m, [] => m == 0
  | m, (s, g) :: ws =>
    let v := dig s + m
    (m == 0 || decide ((m + 1 - dig s) / 2 + (1 - v % 2) ≤ g)) && bok (v / 2) ws

/-- The number of carries into the wall `(s, g)` before its gap is used up. -/
def own (s : Bool) (g : Nat) : Nat := if s then 2 * g - 1 else 2 * g

/-- The number of visits that only count, at most `M`. -/
def lim : Nat → Ws → Nat
  | _, [] => 0
  | M, (s, g) :: ws =>
    if M = 0 then 0 else
      let M1 := min M (own s g)
      let c := (dig s + M1) / 2
      if c = 0 then M1 else
        let c' := lim c ws
        if c' = c then M1 else min M1 (2 * c' + 1 - dig s)

def maxm : Ws → Nat
  | [] => 0
  | (s, g) :: ws => lim (own s g) ((s, g) :: ws)

/-- The walls `0` with no gap at the end are blank cells. -/
def trimF : Ws → Ws
  | [] => []
  | (s, g) :: ws => match trimF ws with
    | [] => if s = false ∧ g = 0 then [] else [(s, g)]
    | w :: ws' => (s, g) :: w :: ws'

/-- `wres` with the state of the return (`true`: D-mode) in one pass. -/
def fres (t : Tw) : List It → Option (Bool × WR)
  | [] => some (match t with | .one _ _ => false | .ann _ _ => false | .ovf => true | .pt _ _ => true, wT t)
  | .one m :: is => match fres t is with
    | none => none
    | some (f, w) => if w.e ≤ m then some (f, wI (.one m) (if f then .F else .E) w) else none
  | .pair b :: is => match fres t is with
    | none => none
    | some (f, w) => if w.e ≤ b then some (!f, wI (.pair b) (if f then .F else .E) w) else none

/-- One visit. -/
def wfast (a0 : Nat) (ws : Ws) : Option (Nat × Ws) :=
  match wparse ws with
  | none => none
  | some (is, t) => match fres t is with
    | none => none
    | some (false, w) => some (a0 + 1 + w.d - w.e, trimF w.ws)
    | some (true, w) => some (0, trimF ((false, a0 + 1 + w.d - w.e) :: w.ws))

/-- A word, and a number of steps that the run took at least. -/
structure Mt where
  a0 : Nat
  ws : Ws
  t : Nat

def mstep (s : Mt) : Option Mt :=
  let m := maxm s.ws
  if m = 0 then (wfast s.a0 s.ws).map fun w => ⟨w.1, w.2, s.t⟩
  else some ⟨s.a0 + 2 * m, trimF (bk m s.ws), s.t + 6 * (m * (s.a0 + (m - 1)))⟩

def mrun : Nat → Mt → Option Mt
  | 0, s => some s
  | k + 1, s => match mstep s with
    | none => none
    | some s' => mrun k s'

/-- Whether `k` moves are defined and take at least `B` steps. -/
def far (k : Nat) (w : Nat × Ws) (B : Nat) : Bool :=
  match mrun k ⟨w.1, w.2, 0⟩ with
  | none => false
  | some s => decide (B ≤ s.t)

/-! ## The proofs -/

/-- From the visit with word `w` to the visit with word `w'` in at least `t` steps. -/
def Rw (t a : Nat) (ws : Ws) (a' : Nat) (ws' : Ws) : Prop :=
  ∃ n, t ≤ n ∧ steps n ⟨blank, visitR a ws, .F⟩ = some ⟨blank, visitR a' ws', .F⟩

theorem Rw.trans {t u a b c : Nat} {A B C : Ws} (h : Rw t a A b B) (h' : Rw u b B c C) : Rw (t + u) a A c C := by
  obtain ⟨n, h1, h⟩ := h; obtain ⟨m, h2, h'⟩ := h'
  exact ⟨n + m, by omega, steps_seq H18046.trans h h'⟩

/-- One counting visit on the walls. -/
def inc : Ws → Option Ws
  | (true, c + 1) :: r => some ((false, c) :: r)
  | (false, g + 1) :: r => (inc r).map ((true, g + 1) :: ·)
  | _ => none

theorem inc_shape : ∀ (ws ws' : Ws), inc ws = some ws' → ∃ (ms : List Nat) (c : Nat) (r : Ws),
    ws = ms.map (fun m => (false, m + 1)) ++ (true, c + 1) :: r ∧ ws' = ms.map (fun m => (true, m + 1)) ++ (false, c) :: r := by
  intro ws
  fun_induction inc ws with
  | case1 c r => intro ws' h; cases h; exact ⟨[], c, r, rfl, rfl⟩
  | case2 g r ih =>
    intro ws' h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨r', h1, rfl⟩ := h
    obtain ⟨ms, c, r2, e1, e2⟩ := ih _ h1
    exact ⟨g :: ms, c, r2, by simp [e1], by simp [e2]⟩
  | case3 => intro ws' h; cases h

theorem encW_Wp (r : Ws) : ∀ ms : List Nat, encW (ms.map (fun m => (false, m + 1)) ++ r) = Wp ms (encW r)
  | [] => rfl
  | m :: ms => by simp only [List.map_cons, List.cons_append, encW, Wp, encW_Wp r ms]

theorem encW_Wq (r : Ws) : ∀ ms : List Nat, encW (ms.map (fun m => (true, m + 1)) ++ r) = Wq ms (encW r)
  | [] => rfl
  | m :: ms => by simp only [List.map_cons, List.cons_append, encW, Wq, encW_Wq r ms]

theorem inc_ok {ws ws' : Ws} (h : inc ws = some ws') (a : Nat) : Rw (6 * a) a ws (a + 2) ws' := by
  obtain ⟨ms, c, r, rfl, rfl⟩ := inc_shape ws ws' h
  have := visit a ms c blank (encW r)
  simp only [cons_false_blank] at this
  refine ⟨_, ?_, by simp only [visitR, encW_Wp, encW_Wq, encW]; exact this⟩
  omega

theorem bk_zero : ∀ ws : Ws, bk 0 ws = ws
  | [] => rfl
  | (s, g) :: ws => rfl

theorem bk_cons (m : Nat) (s : Bool) (g : Nat) (ws : Ws) :
    bk m ((s, g) :: ws) = ((dig s + m) % 2 == 0, g - (m + 1 - dig s) / 2) :: bk ((dig s + m) / 2) ws := by
  by_cases h : m = 0
  · subst h; cases s <;> simp [bk, dig, bk_zero]
  · simp [bk, h]

theorem bk_succ : ∀ (ws : Ws) (m : Nat), bok (m + 1) ws = true → bok m ws = true ∧ inc (bk m ws) = some (bk (m + 1) ws)
  | [], m, h => by simp [bok] at h
  | (s, g) :: ws, m, h => by
    have hs : dig s ≤ 1 := by cases s <;> simp [dig]
    simp only [bok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have h1 := h1.resolve_left (by omega)
    simp only [bk_cons]
    rcases Nat.mod_two_eq_zero_or_one (dig s + m) with hv | hv
    · -- the wall is `1`: the head turns here
      have e1 : (dig s + (m + 1)) / 2 = (dig s + m) / 2 := by omega
      have e2 : (dig s + (m + 1)) % 2 = 1 := by omega
      rw [e1] at h2
      rw [e1, e2, hv]
      refine ⟨⟨by omega, h2⟩, ?_⟩
      obtain ⟨c, hc⟩ : ∃ c, g - (m + 1 - dig s) / 2 = c + 1 := ⟨g - (m + 1 - dig s) / 2 - 1, by omega⟩
      rw [hc]
      simp only [beq_self_eq_true, inc]
      congr 2
      simp; omega
    · -- the wall is `0`: the head passes
      have e1 : (dig s + (m + 1)) / 2 = (dig s + m) / 2 + 1 := by omega
      have e2 : (dig s + (m + 1)) % 2 = 0 := by omega
      rw [e1] at h2
      rw [e1, e2, hv]
      obtain ⟨i1, i2⟩ := bk_succ ws _ h2
      refine ⟨⟨by omega, i1⟩, ?_⟩
      obtain ⟨c, hc⟩ : ∃ c, g - (m + 1 - dig s) / 2 = c + 1 := ⟨g - (m + 1 - dig s) / 2 - 1, by omega⟩
      rw [hc]
      show inc ((false, c + 1) :: _) = _
      simp only [inc, i2, Option.map_some]
      congr 2
      simp; omega

theorem bk_ok (ws : Ws) (a : Nat) : ∀ m : Nat, bok m ws = true → Rw (6 * (m * (a + (m - 1)))) a ws (a + 2 * m) (bk m ws) := by
  intro m
  induction m with
  | zero => intro _; rw [bk_zero]; exact ⟨0, by simp, rfl⟩
  | succ m ih =>
    intro h
    obtain ⟨h1, h2⟩ := bk_succ ws m h
    obtain ⟨n, hn, hr⟩ := (ih h1).trans (inc_ok h2 (a + 2 * m))
    refine ⟨n, Nat.le_trans ?_ hn, hr⟩
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have e1 : (m + 1 + 1) * (a + (m + 1)) = (m + 1) * (a + m) + (m + 1) + (a + (m + 1)) := by
        rw [Nat.succ_mul (m + 1), ← Nat.add_assoc a, Nat.mul_succ]
      omega

theorem bok_zero : ∀ ws : Ws, bok 0 ws = true
  | [] => rfl
  | (s, g) :: ws => by cases s <;> simp [bok, dig, bok_zero ws]

theorem lim_ok : ∀ (ws : Ws) (M m : Nat), m ≤ lim M ws → m ≤ M ∧ bok m ws = true
  | [], M, m, h => by simp [lim] at h; simp [bok, h]
  | (s, g) :: ws, M, m, h => by
    have hs : dig s ≤ 1 := by cases s <;> simp [dig]
    simp only [lim] at h
    split at h
    · rename_i hM
      obtain rfl : m = 0 := by omega
      exact ⟨by omega, bok_zero _⟩
    · have hown : m ≤ own s g → (m = 0 ∨ (m + 1 - dig s) / 2 + (1 - (dig s + m) % 2) ≤ g) := by
        cases s <;> simp only [own, dig, ite_true, Bool.false_eq_true, ite_false] <;> omega
      have key : m ≤ min M (own s g) → bok ((dig s + m) / 2) ws = true → m ≤ M ∧ bok m ((s, g) :: ws) = true := by
        intro h1 h2
        refine ⟨by omega, ?_⟩
        simp only [bok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨hown (by omega), h2⟩
      split at h
      · rename_i h0
        exact key h (by rw [show (dig s + m) / 2 = 0 by omega]; exact bok_zero _)
      · split at h
        · rename_i h1
          exact key h (lim_ok ws _ _ (by rw [h1]; omega)).2
        · exact key (by omega) (lim_ok ws ((dig s + min M (own s g)) / 2) _ (by omega)).2

theorem maxm_ok : ∀ (ws : Ws) (m : Nat), m ≤ maxm ws → bok m ws = true
  | [], m, h => by simp [maxm] at h; simp [bok, h]
  | (_, _) :: _, _, h => (lim_ok _ _ _ h).2

theorem trimF_eq : ∀ ws : Ws, trimF ws = trimW ws
  | [] => rfl
  | (s, g) :: ws => by
    rw [trimF, trimF_eq ws, trimW]
    cases h : trimW ws with
    | nil => simp
    | cons w ws' => simp

theorem fres_ok (t : Tw) : ∀ (is : List It) (f : Bool) (w : WR), fres t is = some (f, w) →
    okB t is = true ∧ w = wres t is ∧ (res is (toT t)).st = (if f then .F else .E)
  | [], f, w, h => by
    simp only [fres, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases t <;> exact ⟨rfl, rfl, rfl⟩
  | i :: is, f, w, h => by
    have hres : res (i :: is) (toT t) = resI i (res is (toT t)) := rfl
    have hw : wres t (i :: is) = wI i (res is (toT t)).st (wres t is) := rfl
    have key : ∀ f1 w1, fres t is = some (f1, w1) → okB t is = true ∧ w1 = wres t is ∧
        (res is (toT t)).st = (if f1 then .F else .E) ∧ w1.e = (res is (toT t)).pmin := by
      intro f1 w1 h1
      obtain ⟨a, b, c⟩ := fres_ok t is f1 w1 h1
      exact ⟨a, b, c, by rw [b]; exact (G_eq t is (okB_ok t is a)).1⟩
    cases i with
    | one m =>
      simp only [fres] at h
      split at h
      · cases h
      · rename_i f1 w1 h1
        obtain ⟨a, b, c, d⟩ := key f1 w1 h1
        split at h
        · rename_i h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨?_, by rw [hw, c, b], by rw [hres]; exact c⟩
          simp only [okB, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨a, by omega⟩
        · cases h
    | pair m =>
      simp only [fres] at h
      split at h
      · cases h
      · rename_i f1 w1 h1
        obtain ⟨a, b, c, d⟩ := key f1 w1 h1
        split at h
        · rename_i h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨?_, by rw [hw, c, b], ?_⟩
          · simp only [okB, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨a, by omega⟩
          · rw [hres]; simp only [resI, c]; cases f1 <;> rfl
        · cases h

theorem wfast_ok {a : Nat} {ws : Ws} {w : Nat × Ws} (h : wfast a ws = some w) : wstep (a, ws) = some w := by
  unfold wfast at h
  unfold wstep
  split at h
  · cases h
  · rename_i is t hp
    simp only [hp]
    split at h
    · cases h
    · rename_i w1 h1
      obtain ⟨a1, b, c⟩ := fres_ok t is _ _ h1
      cases h
      simp [a1, c, b, trimF_eq]
    · rename_i w1 h1
      obtain ⟨a1, b, c⟩ := fres_ok t is _ _ h1
      cases h
      simp [a1, c, b, trimF_eq]

theorem mstep_ok {s s' : Mt} (h : mstep s = some s') : ∃ u, s'.t = s.t + u ∧ Rw u s.a0 s.ws s'.a0 s'.ws := by
  unfold mstep at h
  simp only at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨n, _, hn⟩ := wstep_sound _ _ (wfast_ok hw)
    exact ⟨0, rfl, n, Nat.zero_le _, hn⟩
  · cases h
    refine ⟨_, rfl, ?_⟩
    obtain ⟨n, h1, h2⟩ := bk_ok s.ws s.a0 _ (maxm_ok s.ws _ (Nat.le_refl _))
    exact ⟨n, h1, by simp only [visitR, trimF_eq, encW_trimW] at h2 ⊢; exact h2⟩

theorem mrun_ok : ∀ (k : Nat) (s s' : Mt), mrun k s = some s' → ∃ u, s'.t = s.t + u ∧ Rw u s.a0 s.ws s'.a0 s'.ws := by
  intro k
  induction k with
  | zero => intro s s' h; cases h; exact ⟨0, rfl, 0, Nat.le_refl _, rfl⟩
  | succ k ih =>
    intro s s' h
    simp only [mrun] at h
    split at h
    · cases h
    · rename_i s1 e
      obtain ⟨u, h1, h2⟩ := mstep_ok e
      obtain ⟨v, h3, h4⟩ := ih s1 s' h
      exact ⟨u + v, by omega, h2.trans h4⟩

/-- **Bounded run**: if `k` moves from the word `w` of a visit that is reached are defined and take at least `B` steps, the machine
does not halt in its first `B` steps from that start. -/
theorem far_ok {k B n : Nat} {q : St} {w : Nat × Ws}
    (hr : TM.steps trans n (blankCfg q) = some ⟨blank, visitR w.1 w.2, .F⟩) (h : far k w B = true) :
    ∀ t, t ≤ B → ∃ c, TM.steps trans t (blankCfg q) = some c := by
  unfold far at h
  split at h
  · cases h
  · rename_i s e
    obtain ⟨u, h1, m, h2, h3⟩ := mrun_ok k _ s e
    have hB := of_decide_eq_true h
    simp only at h1
    exact TM.PowSieve.runs_to fun _ => ⟨_, _, by omega, steps_seq trans hr h3⟩

end H18046
