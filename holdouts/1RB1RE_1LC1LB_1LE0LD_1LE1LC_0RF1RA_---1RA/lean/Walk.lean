import Epochs
import TM.RadixWalk

/-!
# 1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA: many epochs at once

An epoch starts at the visit `[6, 4, 1^m, L]`.  A row of sweeps turns the `m` 1s into a run of `6 (m / 2) + 6`, and a few visits later this run falls
into about `3 (m / 2)` 1s.  These visits look at the parity of `m` and at the stack `L`, not at the length of the long run: `sym` follows them with the
long run left open (`loop_ok`).  So `m` goes to `3 (m / 2) + a`, where `a` and the next stack depend on `L` and on `m` modulo 2, and the last
binary digits of `m` decide many epochs (`TM/RadixWalk.lean`).
-/

set_option autoImplicit false

namespace H175628

open TM

/-! ## A visit with a long first run -/

/-- The list after a visit whose first run has the half-length `h`: `A a p` is `[2 h + a, p]`, `B l` is `[6, 4, 1^(h - 5), l]`. -/
inductive Out where
  | A (a : Nat) (p : P)
  | B (l : List (Nat × Nat))

def Out.at (h : Nat) : Out → P
  | .A a p => .put 0 (2 * h + a) p
  | .B l => .put 0 6 (.put 0 4 (P.tl (P.tl (P.tl (P.tl (P.tl (h, l)))))))

/-- `fC`, `fB`, `fE`, `fS` with the long run below the even runs `cs`. -/
def sC : List Nat → P → Out
  | [], p => .A (3 + p.tl.hd) p.tl.tl
  | [c], p => .B ((2 * c + 4 + p.tl.hd, p.tl.tl.1) :: p.tl.tl.2)
  | c :: t :: cs, p => sC cs (.put t (2 * c + 4 + p.tl.hd) p.tl.tl)

def sB : List Nat → Nat → P → Out
  | t :: cs, w, p => sC cs (.put t (w + 1) p)
  | [], w, p => .B ((w + 1, p.1) :: p.2)

def sE (cs : List Nat) (r : Nat) : P → Out
  | (0, []) => sC cs ((r + 1) / 2 + 1, [])
  | p => sB cs (r + p.hd + 1) p.tl

def sS : List Nat → Nat → List (Nat × Nat) → Option Out
  | cs, m + 1, l => some (sE cs 1 (m, l))
  | _, 0, [] => none
  | cs, 0, (e, k) :: l => if e % 2 = 0 then sS ((e / 2) :: cs) k l else some (sE cs e (k, l))

theorem sC_ok (h : Nat) : ∀ (cs : List Nat) (p : P), fC (cs ++ [h]) p = (sC cs p).at h
  | [], p => by
    show P.put 0 (2 * h + 3 + p.tl.hd) p.tl.tl = P.put 0 (2 * h + (3 + p.tl.hd)) p.tl.tl
    rw [Nat.add_assoc]
  | [c], p => rfl
  | c :: t :: cs, p => by
    show fC (cs ++ [h]) _ = _
    rw [sC_ok h cs]; rfl

theorem sB_ok (h : Nat) (cs : List Nat) (w : Nat) (p : P) : fB (cs ++ [h]) w p = (sB cs w p).at h := by
  cases cs with
  | nil => rfl
  | cons t cs => exact sC_ok h cs _

theorem sE_ok (h : Nat) (cs : List Nat) (r : Nat) (p : P) : fE (cs ++ [h]) r p = (sE cs r p).at h := by
  match p with
  | (0, []) => exact sC_ok h cs _
  | (m + 1, l) => exact sB_ok h cs _ _
  | (0, (e, k) :: l) => exact sB_ok h cs _ _

theorem sS_ok (h : Nat) : ∀ (l : List (Nat × Nat)) (cs : List Nat) (m : Nat), fS (cs ++ [h]) m l = (sS cs m l).map (Out.at h)
  | l, cs, m + 1 => by rw [fS, sS, sE_ok]; rfl
  | [], cs, 0 => rfl
  | (e, k) :: l, cs, 0 => by
    rw [fS, sS]
    split
    · exact sS_ok h l ((e / 2) :: cs) k
    · rw [sE_ok]; rfl

theorem vis_reach {p q : P} (hD : D p.l) (h : vis p = some q) : D q.l ∧ Reach (V p.l) (V q.l) := by
  have hv : visit p.l = some q.l := by rw [← vis_l, h]; rfl
  obtain ⟨h1, n, _, h2⟩ := (visit_step _ hD).1 _ hv
  exact ⟨h1, n, h2⟩

/-! ## An epoch -/

/-- The start of an epoch. -/
def ep (m : Nat) (L : List (Nat × Nat)) : P := (0, (6, 0) :: (4, m) :: L)

/-- The visits from `[6 q + x, p]` to the next epoch, `[6, 4, 1^(3 q + y - 5), l]`: gives `l` and `y`. -/
def loop : Nat → Nat → P → Option (List (Nat × Nat) × Nat)
  | 0, _, _ => none
  | f + 1, x, (k, l) =>
    match sS [] k l with
    | none => none
    | some (.B l') => some (l', (x + 2) / 2)
    | some (.A a p) => loop f (2 * ((x + 2) / 2) + a) p

theorem loop_ok (q : Nat) (hq : 2 ≤ q) : ∀ (f x : Nat) (p : P) (l : List (Nat × Nat)) (y : Nat), loop f x p = some (l, y) →
    D (P.put 0 (6 * q + x) p).l →
    D (ep (3 * q + y - 5) l).l ∧ Reach (V (P.put 0 (6 * q + x) p).l) (V (ep (3 * q + y - 5) l).l) := by
  intro f
  induction f with
  | zero => intro x p l y h; cases h
  | succ f ih =>
    rintro x ⟨k, l₀⟩ l y h hD
    simp only [loop] at h
    have hv : vis (P.put 0 (6 * q + x) (k, l₀)) = (sS [] k l₀).map (Out.at (3 * q + (x + 2) / 2)) := by
      show fS ([] ++ [(6 * q + x + 2) / 2]) k l₀ = _
      rw [sS_ok, show (6 * q + x + 2) / 2 = 3 * q + (x + 2) / 2 by omega]
    split at h
    · cases h
    · next l' e =>
      cases h
      rw [e] at hv
      obtain ⟨h1, h2⟩ := vis_reach hD hv
      have e2 : Out.at (3 * q + (x + 2) / 2) (.B l) = ep (3 * q + (x + 2) / 2 - 5) l := by
        obtain ⟨g, hg⟩ : ∃ g, 3 * q + (x + 2) / 2 = g + 5 := ⟨3 * q + (x + 2) / 2 - 5, by omega⟩
        rw [hg]; rfl
      rw [e2] at h1 h2
      exact ⟨h1, h2⟩
    · next a p e =>
      rw [e] at hv
      obtain ⟨h1, h2⟩ := vis_reach hD hv
      have e2 : Out.at (3 * q + (x + 2) / 2) (.A a p) = P.put 0 (6 * q + (2 * ((x + 2) / 2) + a)) p := by
        show P.put 0 _ p = _
        congr 1; omega
      rw [e2] at h1 h2
      obtain ⟨h3, h4⟩ := ih _ p l y h h1
      exact ⟨h3, h2.trans h4⟩

/-- An epoch as a pass on `m` in base 2. -/
def epoch : RadixWalk.Walk (List (Nat × Nat)) where
  p := 2
  lp := 1
  gap := 10
  digs _ := 1
  mul _ := 3
  nxt L r := match loop 1000 6 (0, (4, r) :: L) with
    | none => none
    | some (l, y) => some (l, (y : Int) - 5)
  need _ := 4

/-- The machine comes from blank tape to the epoch `[6, 4, 1^m, L]`. -/
def At (L : List (Nat × Nat)) (m : Nat) : Prop := D (ep m L).l ∧ Reach init (V (ep m L).l)

theorem epoch_rule : RadixWalk.Rule epoch At := by
  rintro L q r L' a hr hneed hn ⟨hD, hR⟩
  simp only [epoch, Nat.pow_one] at hr hneed hn hD hR ⊢
  split at hn
  · cases hn
  next l y hl =>
  cases hn
  have hq : 2 ≤ q := by omega
  have hm : mv (ep (2 * q + r) L) = some (P.put 0 (6 * q + 6) (0, (4, r) :: L)) := by
    obtain ⟨g, rfl⟩ : ∃ g, q = g + 1 := ⟨q - 1, by omega⟩
    show mv (0, (6, 0) :: (4, 2 * (g + 1) + r) :: L) = _
    rw [show 2 * (g + 1) + r = 2 * g + r + 2 by omega]
    show some (0, (6 + 6 * ((2 * g + r) / 2 + 1), 0) :: (4, (2 * g + r) % 2) :: L) = _
    rw [show 6 + 6 * ((2 * g + r) / 2 + 1) = 6 * (g + 1) + 6 by omega, show (2 * g + r) % 2 = r by omega]; rfl
  obtain ⟨h1, h2⟩ := mv_reach _ _ hD hm
  obtain ⟨h3, h4⟩ := loop_ok q hq _ _ _ _ _ hl h1
  exact ⟨3 * q + y - 5, ⟨h3, hR.trans (h2.trans h4)⟩, by omega⟩

/-- `K` visits or rows of sweeps to the start of an epoch, then at most `f` jumps until `m` has at least `B` binary digits; whether the row of sweeps
there takes `10^E` steps. -/
def far (K f B E : Nat) : Bool :=
  match run K (0, [(12, 9)]) with
  | some (0, (6, 0) :: (4, m) :: L) =>
    match RadixWalk.run epoch B f L m with
    | none => false
    | some (L', m') => decide (10 ^ E ≤ row (ep m' L'))
  | _ => false

/-- **Bounded run.** If `far K f B E` evaluates to `true`, the machine makes `10^E` steps from blank tape without halting. -/
theorem no_halt_of_far {K f B E : Nat} (h : far K f B E = true) : ∃ c, steps (10 ^ E) init = some c := by
  unfold far at h
  split at h
  case h_2 => cases h
  next m L e =>
  split at h
  · cases h
  next L' m' hr =>
  have hN := of_decide_eq_true h
  obtain ⟨hD, hR⟩ := run_reach K (0, [(12, 9)]) _ D_l0 e
  have h0 : At L m := ⟨hD, Reach.trans ⟨423, blank_to_V⟩ hR⟩
  obtain ⟨⟨hD', n, hn⟩, -⟩ := RadixWalk.run_sound (W := epoch) (show 0 < 2 by decide) (fun _ => show 0 < 3 by decide) epoch_rule B _ _ _ _ _ hr h0
  obtain ⟨c, hc⟩ := row_steps _ hD'
  have h2 := steps_seq trans hn hc
  generalize 10 ^ E = X at *
  rw [show n + row (ep m' L') = X + (n + row (ep m' L') - X) by omega] at h2
  exact steps_le trans h2

end H175628

#print axioms H175628.no_halt_of_far
