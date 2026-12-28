import BB6.RouteExplore
import BB6.HopSteps

/-!
# Every clean tape in a range of widths has a short hop

`sweep` is the clean-tape explorer of `BB6/RouteExplore.lean` made into a check that leaves nothing open: over the clean
tapes of even width W in [lo, hi) it runs rounds of the symbolic model on a residue class of W/2, splits on the next
binary digit where a round is not decided, and closes a class at the first clean tape that is wider than the start and
at most J cells wider.  A class that is not closed after `d` splits (or where the explorer gives up) is closed by running each of its
members in the range one by one (`classJ`).  `sweep_sound`: if it returns true, every clean tape in the range has a hop
(`Hop`, `BB6/HopSteps.lean`) of at most J cells.  No tree is stored, and the two halves of a class are run as parallel
tasks through the first `par` splits.
-/

namespace BB6.Sym
open BB6

/-- Run at most `g` rounds from a round start, until a one-marker clean tape wider than `W0`; it must be at most `J` wider. -/
def toHop (J W0 : Nat) : Nat → List Mark → Nat → Bool
  | 0, _, _ => false
  | g + 1, ms, W =>
    match roundZ 1000 [] 1 ms W with
    | .newRound ms' W' => if wider1 ms' W' W0 = true then decide (W' ≤ W0 + J) else toHop J W0 g ms' W'
    | _ => false

theorem toHop_sound (J W0 : Nat) : ∀ (g : Nat) (ms : List Mark) (W : Nat), toHop J W0 g ms W = true →
    ∃ n W', 0 < n ∧ roundsZ 1000 n ms W = .newRound [⟨.M, W' - 2⟩] W' ∧ W0 < W' ∧ W' ≤ W0 + J := by
  intro g
  induction g with
  | zero => intro ms W h; cases h
  | succ g ih =>
    intro ms W h
    simp only [toHop] at h
    split at h
    · next ms' W' hr =>
      split at h
      · next hw =>
        obtain ⟨rfl, hlt⟩ := wider1_eq hw
        exact ⟨1, W', Nat.one_pos, by simp [roundsZ, hr], hlt, of_decide_eq_true h⟩
      · obtain ⟨n, W'', -, hr', hlt⟩ := ih ms' W' h
        exact ⟨n + 1, W'', by omega, by simp only [roundsZ, hr]; exact hr', hlt⟩
    · cases h

/-- The clean tape of width `W` has a hop of at most `J` cells, found by running it. -/
def hopB (J W : Nat) : Bool := toHop J W 10000 [⟨.M, W - 2⟩] W

theorem hopB_sound {J W : Nat} (h : hopB J W = true) : Hop J W := toHop_sound J W 10000 _ _ h

/-- Every member W = 2 (r + 2^k j) of the class (r, k) with lo ≤ W < hi passes `hopB`. -/
def classJ (J lo hi r k : Nat) : Bool :=
  (List.range (hi / 2 ^ (k + 1) + 1)).all fun j =>
    let W := 2 * (r + 2 ^ k * j)
    !(decide (lo ≤ W) && decide (W < hi)) || hopB J W

theorem classJ_sound {J lo hi r k : Nat} (h : classJ J lo hi r k = true) (a : Nat)
    (h1 : lo ≤ 2 * (r + 2 ^ k * a)) (h2 : 2 * (r + 2 ^ k * a) < hi) : hopB J (2 * (r + 2 ^ k * a)) = true := by
  unfold classJ at h
  rw [List.all_eq_true] at h
  have hj : a < hi / 2 ^ (k + 1) + 1 := by
    have : a ≤ hi / 2 ^ (k + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos (k + 1)), Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ k)]
      omega
    omega
  have := h a (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
  rcases this with (h3 | h3) | h3
  · exact absurd h1 h3
  · exact absurd h2 h3
  · exact h3

/-- The width `sW` is at most `J` more than `w0` on the whole class. -/
def nearB (J : Nat) (sW w0 : YForm) (ts : List YForm) (Γ : Int) : Bool :=
  widerB (w0.addc (J + 1)) sW ts Γ

theorem nearB_sound {y : List Int} {ts : List YForm} {Γ : Int} (hy : inCone ts Γ y) {J : Nat} {sW w0 : YForm}
    {Wn W0 : Nat} (hW : agN y sW Wn) (h0 : agN y w0 W0) (h : nearB J sW w0 ts Γ = true) : Wn ≤ W0 + J := by
  have := widerB_sound hy (agN_addc h0 (J + 1)) hW h
  omega

/-- Both of two running tasks return true. -/
@[noinline] def bothGet (a b : Task Bool) : Bool := a.get && b.get

variable (Γ : Int) (J lo hi : Nat)

/-- The check of a node: the class W/2 ≡ r (mod 2^k), the round start it has reached (`moved`: after at least one round),
its width `w0` at the start; `S` steps, `d` splits and `nd` drops are left, the next `par` splits run in parallel. -/
def sweep : Nat → Nat → Nat → Nat → Bool → List SMark → YForm → YForm → List YForm → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _, r, k => classJ J lo hi r k
  | S + 1, par, d, nd, moved, ss, sW, w0, ts, r, k =>
    if (moved && symClean1 ss sW && widerB sW w0 ts Γ && nearB J sW w0 ts Γ) = true then true else
    match symRoundZ ts Γ 1000 [] (YForm.const 1) ss sW with
    | some (.newRound ss' sW') => sweep S par d nd true ss' sW' w0 ts r k
    | some _ => classJ J lo hi r k
    | none =>
      match splitStep ts Γ ss sW with
      | none =>
        match nd, coneMin ts Γ with
        | nd + 1, some z =>
          if (coneFrom ts Γ z && decide (0 ≤ z) && hopB J (2 * (r + 2 ^ k * z.toNat))) = true then
            sweep S par d nd moved ss sW w0 [dropCone Γ z] r k
          else classJ J lo hi r k
        | _, _ => classJ J lo hi r k
      | some (none, 0) =>
        match d with
        | 0 => classJ J lo hi r k
        | d + 1 =>
          match par with
          | 0 =>
            sweep S 0 d 4 moved (substL ss 0 0) (sW.subst 0 0) (w0.subst 0 0) (substT ts 0 0) r (k + 1) &&
              sweep S 0 d 4 moved (substL ss 0 1) (sW.subst 0 1) (w0.subst 0 1) (substT ts 0 1) (r + 2 ^ k) (k + 1)
          | par + 1 =>
            bothGet
              (Task.spawn fun _ =>
                sweep S par d 4 moved (substL ss 0 0) (sW.subst 0 0) (w0.subst 0 0) (substT ts 0 0) r (k + 1))
              (Task.spawn fun _ =>
                sweep S par d 4 moved (substL ss 0 1) (sW.subst 0 1) (w0.subst 0 1) (substT ts 0 1) (r + 2 ^ k) (k + 1))
      | some _ => classJ J lo hi r k

/-- **The check is sound**: at a member of the class in the range, whose run from the clean tape has reached the round start of the
node, the clean tape has a hop. -/
theorem sweep_sound : ∀ (S par d nd : Nat) (moved : Bool) (ss : List SMark) (sW w0 : YForm) (ts : List YForm) (r k : Nat),
    sweep Γ J lo hi S par d nd moved ss sW w0 ts r k = true →
    ∀ (a W0 n Wn : Nat) (ms : List Mark), W0 = 2 * (r + 2 ^ k * a) → lo ≤ W0 → W0 < hi →
    inCone ts Γ [(a : Int), 0] → agL [(a : Int), 0] ss ms → agN [(a : Int), 0] sW Wn → agN [(a : Int), 0] w0 W0 →
    roundsZ 1000 n [⟨.M, W0 - 2⟩] W0 = .newRound ms Wn → (moved = true → 0 < n) → Hop J W0 := by
  intro S
  induction S with
  | zero =>
    intro par d nd moved ss sW w0 ts r k h a W0 n Wn ms e h1 h2 _ _ _ _ _ _
    subst e
    exact hopB_sound (classJ_sound h a h1 h2)
  | succ S ih =>
    intro par d nd moved ss sW w0 ts r k h a W0 n Wn ms e h1 h2 hy hs hW h0 hr hm
    have hdirect : classJ J lo hi r k = true → Hop J W0 := by
      intro h; subst e; exact hopB_sound (classJ_sound h a h1 h2)
    rw [sweep.eq_def] at h
    dsimp only at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hm', hc1⟩, hw⟩, hn⟩ := hc
      obtain ⟨-, rfl⟩ := symClean1_sound hs hW hc1
      exact ⟨n, Wn, hm hm', hr, widerB_sound hy hW h0 hw, nearB_sound hy hW h0 hn⟩
    split at h
    · next ss' sW' hsr =>
      have hag := symRoundsZ_sound ts Γ hy 1000 1 ss ms sW Wn (.newRound ss' sW') hs hW (by simp [symRoundsZ, hsr])
      generalize hcr : roundsZ 1000 1 ms Wn = cr at hag
      cases cr with
      | newRound ms₁ W₁ =>
        exact ih par d nd true ss' sW' w0 ts r k h a W0 (n + 1) W₁ ms₁ e h1 h2 hy hag.1 hag.2 h0
          (by rw [roundsZ_add 1000 n 1 _ _ _ _ hr]; exact hcr) (fun _ => by omega)
      | _ => exact absurd hag id
    · exact hdirect h
    · split at h
      · split at h
        · next nd' z _ =>
          split at h
          · next hd =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
            obtain ⟨⟨hcf, hz0⟩, hhop⟩ := hd
            have hza : z ≤ a := coneFrom_sound hcf hy
            by_cases hz : (a : Int) = z
            · have : z.toNat = a := by omega
              rw [this, ← e] at hhop
              exact hopB_sound hhop
            · exact ih par d nd' moved ss sW w0 _ r k h a W0 n Wn ms e h1 h2 (inCone_dropCone (by omega)) hs hW h0 hr hm
          · exact hdirect h
        · exact hdirect h
      · split at h
        · exact hdirect h
        · next d' =>
          -- the two halves, whether run in parallel or not
          have key : ∃ p, sweep Γ J lo hi S p d' 4 moved (substL ss 0 0) (sW.subst 0 0) (w0.subst 0 0) (substT ts 0 0) r (k + 1) = true ∧
              sweep Γ J lo hi S p d' 4 moved (substL ss 0 1) (sW.subst 0 1) (w0.subst 0 1) (substT ts 0 1) (r + 2 ^ k) (k + 1) = true := by
            split at h
            · exact ⟨0, by simpa only [Bool.and_eq_true] using h⟩
            · next p => exact ⟨p, by simpa only [bothGet, Task.spawn, Bool.and_eq_true] using h⟩
          obtain ⟨p, k0, k1⟩ := key
          have hy' := lift_half [(a : Int), 0] 0 (by simp)
          simp only [List.getD_cons_zero, List.set_cons_zero, show (a : Int) / 2 = ((a / 2 : Nat) : Int) by omega] at hy'
          have hl : 0 < [((a / 2 : Nat) : Int), 0].length := by simp
          rcases Nat.mod_two_eq_zero_or_one a with he | he
          · rw [show (a : Int) % 2 = 0 by omega] at hy'
            rw [hy'] at hy hs hW h0
            refine ih p d' 4 moved _ _ _ _ r (k + 1) k0 (a / 2) W0 n Wn ms ?_ h1 h2 (inCone_subst hl hy)
              (agL_subst hl hs) (agN_subst hl hW) (agN_subst hl h0) hr hm
            rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)]
            exact e
          · rw [show (a : Int) % 2 = 1 by omega] at hy'
            rw [hy'] at hy hs hW h0
            refine ih p d' 4 moved _ _ _ _ (r + 2 ^ k) (k + 1) k1 (a / 2) W0 n Wn ms ?_ h1 h2 (inCone_subst hl hy)
              (agL_subst hl hs) (agN_subst hl hW) (agN_subst hl h0) hr hm
            have ha : 2 ^ k * a = 2 ^ k * (2 * (a / 2)) + 2 ^ k := by
              conv => lhs; rw [show a = 2 * (a / 2) + 1 by omega]
              rw [Nat.mul_add, Nat.mul_one]
            rw [e, ha, Nat.pow_succ, Nat.mul_assoc]
            omega
      · exact hdirect h

/-- The check over all clean tapes of even width in [lo, hi): the class of all W/2, cone W ≥ lo. -/
def sweepAll (J lo hi par d : Nat) : Bool :=
  sweep lo J lo hi (10000 + d) par d 4 false [⟨.M, ⟨-2, [2, 0]⟩⟩] ⟨0, [2, 0]⟩ ⟨0, [2, 0]⟩ [⟨0, [2, 0]⟩] 0 0

/-- **Every clean tape of even width in [lo, hi) has a hop of at most J cells**, if `sweepAll` returns true. -/
theorem sweepAll_sound {J lo hi par d : Nat} (h6 : 6 ≤ lo) (h : sweepAll J lo hi par d = true) (W : Nat) (hW : W % 2 = 0)
    (h1 : lo ≤ W) (h2 : W < hi) : Hop J W := by
  refine sweep_sound lo J lo hi _ par d 4 false _ _ _ _ 0 0 h (W / 2) W 0 W [⟨.M, W - 2⟩] (by omega) h1 h2 ?_ ?_ ?_ ?_ rfl
    (by simp)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    subst ht
    simp only [YForm.eval, dot]
    omega
  · refine ⟨⟨rfl, ?_⟩, trivial⟩
    simp only [agN, YForm.eval, dot]
    omega
  · simp only [agN, YForm.eval, dot]; omega
  · simp only [agN, YForm.eval, dot]; omega

end BB6.Sym
