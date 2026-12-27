import Steps
import TM.BlockQueue

/-!
# 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA: the overflow map, run with a queue

At each overflow the machine depends on `H = C + 2^(M-1) - Y / 2` and the parity of `Y` alone (`phase`, `Phase.lean`).
The tokens read low digits of `H`, and the next `H` is what is left of it, minus the small number `Y' / 2`, plus one
digit 1 at the new top.  `loc` is one overflow on a window of low digits of `H`; `loc_sound` proves that it agrees with
`phase` whatever stands above the window.  So `TM/BlockQueue.lean` can run the map in constant time per overflow on
average.  `loc` answers `no`, and so asks for more digits, when the window runs out, when it is smaller than `Y' / 2`,
and when it might be all of `H = 2^(M-1)`, the only case in which the machine can halt.
-/

namespace H132322

open TM BlockQueue

/-! ## Tokens on a window -/

/-- A `Js` whose string is `d` bits longer than at the start and whose counter is known by its `L` low digits `x`. -/
structure Win where
  k : Bool
  d : Nat
  v : Nat
  L : Nat
  x : Nat

inductive WOut where
  | no
  | done (d Y L c : Nat)
  | more (s : Win)

/-- The full state, with `Z` above the window. -/
def Win.js (s : Win) (m Z : Nat) : Js := ⟨s.k, m + s.d, s.v, s.x + 2 ^ s.L * Z⟩

/-- `nres` when `O` is known by its `L + 1` low digits `o`. -/
def wnres (d v l L o : Nat) : WOut :=
  if o % 2 = 0 then
    if l % 2 = 0 then .done (absW d l + 1) (absV v l) L (o / 2) else .more ⟨false, absW d l, absV v l, L, o / 2⟩
  else if l % 2 = 0 then .done (d + 3 * (l / 2) + 2) (2 ^ (3 * (l / 2)) - 1 + 2 ^ (3 * (l / 2) + 1) * v) L (o / 2)
  else .more ⟨true, d + 3 * (l / 2) + 2, 2 ^ (3 * (l / 2) + 1) * (1 + 2 * v), L + 1, 2 * (o / 2 + 1)⟩

/-- `tok` on the window.  The number of trailing zeros comes from `log2` and is checked. -/
def wtok (s : Win) : WOut :=
  let z := Nat.log2 (s.x ^^^ (s.x - 1))
  let o := s.x >>> (z + 1)
  if (2 * o + 1) <<< z = s.x then
    if s.k then
      if z + 1 ≤ s.L then .more ⟨decide (z % 2 = 1), absW s.d z, absV (s.v + 2 * (2 ^ z - 1)) z, s.L - (z + 1), o⟩
      else .no
    else if z + 2 ≤ s.L then wnres s.d (s.v + 6 * 2 ^ z - 2) (z + 1) (s.L - (z + 2)) o
    else .no
  else .no

def wrun : Nat → Win → WOut
  | 0, _ => .no
  | n + 1, s => match wtok s with
    | .more s' => wrun n s'
    | o => o

/-- One overflow on the window; the flag says whether `Y` is odd. -/
def loc (b : Bool) (L w : Nat) : Loc Bool :=
  if w = 0 ∨ w = 1 <<< (L - 1) then .no
  else match wrun (L + 1) (if b then ⟨true, 0, 0, L + 1, 2 * w⟩ else ⟨false, 1, 1, L, w⟩) with
    | .done d Y L' c =>
      if L' + 1 ≤ L ∧ 2 ≤ d ∧ c >>> L' = 0 ∧ Y / 2 ≤ c then .ok (Y % 2 == 1) (d - 2 + (L - L')) L' (c - Y / 2) else .no
    | _ => .no

/-! ## Soundness -/

theorem tz_eq (z O : Nat) : tz (2 ^ z * (2 * O + 1)) = z := by
  induction z with
  | zero => rw [tz, ite_eq_right (by simp), ite_eq_left (by simp)]
  | succ z ih =>
    have h : 2 ^ (z + 1) * (2 * O + 1) = 2 * (2 ^ z * (2 * O + 1)) := by rw [pow_succ', Nat.mul_assoc]
    have hp := Nat.mul_pos (pow_pos' z) (show 0 < 2 * O + 1 by omega)
    rw [h, tz, ite_eq_right (by omega), ite_eq_right (by omega), Nat.mul_div_cancel_left _ (by omega), ih]

theorem div_eq (z O : Nat) : 2 ^ z * (2 * O + 1) / 2 ^ (z + 1) = O := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (pow_pos' z)]; omega

theorem absW_add (m d l : Nat) : absW (m + d) l = m + absW d l := by unfold absW; split <;> omega

/-- What a token on the window says about the full state. -/
def Agree (m Z : Nat) (o : Out) : WOut → Prop
  | .no => True
  | .done d Y L c => o = .done (m + d) Y (c + 2 ^ L * Z)
  | .more s => o = .more (s.js m Z)

theorem wnres_ok (m Z d v l L o : Nat) : Agree m Z (nres (m + d) v l (o + 2 ^ (L + 1) * Z)) (wnres d v l L o) := by
  have h : 2 ^ (L + 1) * Z = 2 * (2 ^ L * Z) := by rw [pow_succ', Nat.mul_assoc]
  have h2 : (o + 2 ^ (L + 1) * Z) % 2 = o % 2 := by omega
  have h3 : (o + 2 ^ (L + 1) * Z) / 2 = o / 2 + 2 ^ L * Z := by omega
  unfold nres wnres
  rw [h2, h3]
  split <;> split <;> simp only [Agree, Win.js, absW_add, Nat.add_assoc, Out.more.injEq, Js.mk.injEq, true_and]
  omega

theorem wtok_ok (m Z : Nat) (s : Win) :
    Agree m Z (tok (s.js m Z)) (wtok s) ∧ (wtok s = .no ∨ (s.js m Z).H ≠ 0) := by
  obtain ⟨k, d, v, L, x⟩ := s
  unfold wtok
  simp only
  generalize Nat.log2 (x ^^^ (x - 1)) = z
  generalize x >>> (z + 1) = o
  split
  · rename_i hx
    rw [Nat.shiftLeft_eq, Nat.mul_comm] at hx
    have key : ∀ e, z + 1 + e = L → x + 2 ^ L * Z = 2 ^ z * (2 * (o + 2 ^ e * Z) + 1) := by
      intro e he
      rw [← he, ← hx, Nat.pow_add, Nat.pow_succ]; grind
    have hne : (Win.js ⟨k, d, v, L, x⟩ m Z).H ≠ 0 := by
      have := Nat.mul_pos (pow_pos' z) (show 0 < 2 * o + 1 by omega)
      show x + _ ≠ 0; omega
    refine ⟨?_, Or.inr hne⟩
    unfold Win.js tok
    simp only
    split
    · split
      · rename_i hL
        rw [key (L - (z + 1)) (by omega), tz_eq, div_eq]
        simp only [Agree, Win.js, absW_add]
      · trivial
    · split
      · rename_i hL
        rw [key (L - (z + 2) + 1) (by omega), tz_eq, div_eq]
        exact wnres_ok ..
      · trivial
  · exact ⟨trivial, Or.inl rfl⟩

/-- Every token makes the counter smaller. -/
theorem tok_lt (s s' : Js) (h0 : s.H ≠ 0) (h : tok s = .more s') : s'.H < s.H := by
  obtain ⟨k, w, v, H⟩ := s
  have hz := tz_spec H h0
  unfold tok nres at h
  simp only at h h0 ⊢
  generalize H / 2 ^ (tz H + 1) = O at h hz
  have := Nat.le_mul_of_pos_left (2 * O + 1) (pow_pos' (tz H))
  split at h
  · cases h; show O < H; omega
  · split at h
    · split at h
      · cases h
      · cases h; show O / 2 < H; omega
    · split at h
      · cases h
      · cases h; show 2 * (O / 2 + 1) < H; omega

theorem wrun_ok (m Z : Nat) : ∀ (n : Nat) (s : Win) (d Y L c : Nat), wrun n s = .done d Y L c →
    ∀ f, (s.js m Z).H ≤ f → run f (s.js m Z) = (m + d, Y, c + 2 ^ L * Z)
  | 0, _, _, _, _, _, h, _, _ => by cases h
  | n + 1, s, d, Y, L, c, h, f, hf => by
    obtain ⟨h1, h2⟩ := wtok_ok m Z s
    rw [wrun] at h
    generalize wtok s = o at h h1 h2
    cases o with
    | no => cases h
    | done d' Y' L' c' =>
      cases h
      have h0 := h2.resolve_left (by simp)
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [run, ite_eq_right h0, show tok (s.js m Z) = _ from h1]
    | more s' =>
      have h0 := h2.resolve_left (by simp)
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have h3 : tok (s.js m Z) = .more (s'.js m Z) := h1
      rw [run, ite_eq_right h0, h3]
      have := tok_lt _ _ h0 h3
      exact wrun_ok m Z n s' d Y L c h g (by omega)

/-- The orbit meets a configuration with this `H` and this parity of `Y`, and with `Y / 2 ≤ C ≤ 2^(n-1)`. -/
def At (b : Bool) (H n : Nat) : Prop :=
  ∃ i Y C, orbit i = some (n + 1, Y, C) ∧ H = C + 2 ^ n - Y / 2 ∧ b = (Y % 2 == 1) ∧ Y / 2 ≤ C ∧ 2 * C ≤ 2 ^ n

theorem loc_sound : Sound loc At := by
  intro b L w b' g L' w' Z n h hw hL hZ _ ⟨i, Y, C, ho, hH, hb, hY, hC⟩
  unfold loc at h
  split at h
  · cases h
  · rename_i hne
    rw [not_or, Nat.one_shiftLeft] at hne
    have hH2 : w + 2 ^ L * Z ≠ 2 ^ n := by
      intro e
      cases Z with
      | zero =>
        have h1 : 2 ^ n < 2 ^ L := by omega
        have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h1
        exact hne.2 (by rw [show L - 1 = n by omega]; omega)
      | succ Z =>
        have h1 : 2 ^ L ≤ 2 ^ L * (Z + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have h2 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (show 2 ^ L ≤ 2 ^ n by omega)
        have h3 : 2 ^ n = 2 ^ L * 2 ^ (n - L) := by rw [← Nat.pow_add]; congr 1; omega
        have h4 : w = 2 ^ L * 2 ^ (n - L) - 2 ^ L * (Z + 1) := by omega
        rw [← Nat.mul_sub] at h4
        cases hq : 2 ^ (n - L) - (Z + 1) with
        | zero => rw [hq] at h4; exact hne.1 (by simpa using h4)
        | succ q => rw [hq, Nat.mul_add] at h4; omega
    split at h
    · rename_i d Y' L1 c hr
      split at h
      · rename_i hc
        obtain ⟨hc1, hd2, hc2, hc3⟩ := hc
        simp only [Loc.ok.injEq] at h
        obtain ⟨rfl, hd, rfl, rfl⟩ := h
        obtain ⟨p, hp, e⟩ : ∃ p, 1 ≤ p ∧ d = p + 1 := ⟨d - 1, by omega, by omega⟩
        rw [show n + 1 + g - (L - L1) = n + p by omega]
        have hc4 : c < 2 ^ L1 := by
          rw [Nat.shiftRight_eq_div_pow] at hc2
          exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos L1)).mp hc2
        have hrun := wrun_ok n Z _ _ d Y' L1 c hr
        have hph : phase (n + 1, Y, C) = some (n + d, Y', c + 2 ^ L1 * Z) := by
          unfold phase
          simp only [Nat.add_sub_cancel]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ← hH]
          congr 1
          subst hb
          by_cases h1 : Y % 2 = 1
          · simp only [h1, beq_self_eq_true, ↓reduceIte] at hrun ⊢
            have e : 2 * w + 2 ^ (L + 1) * Z = 2 * (w + 2 ^ L * Z) := by rw [pow_succ', Nat.mul_assoc]; omega
            have := hrun _ (Nat.le_refl _)
            simp only [Win.js, e] at this
            exact this
          · simp only [show Y % 2 = 0 by omega] at hrun ⊢
            exact hrun _ (Nat.le_refl _)
        have hC' : c + 2 ^ L1 * Z < 2 ^ n := by
          have h1 : 2 ^ L1 * (Z + 1) ≤ 2 ^ L1 * 2 ^ (n + 1 - L) := Nat.mul_le_mul_left _ hZ
          rw [← Nat.pow_add, Nat.mul_add] at h1
          have h2 : 2 ^ (L1 + (n + 1 - L)) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hn : 2 ^ (n + 1) ≤ 2 ^ (n + p) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ'] at hn
        refine ⟨i + 1, Y', c + 2 ^ L1 * Z, ?_, by omega, rfl, by omega, by omega⟩
        unfold orbit
        rw [ho, show n + p + 1 = n + d by omega]
        exact hph
      · cases h
    · cases h

/-! ## Long runs -/

/-- The state for a configuration of the orbit, all of `H` in the window. -/
def ofConf (p : Nat × Nat × Nat) : BlockQueue.St Bool :=
  ⟨p.2.1 % 2 == 1, p.1 - 1, p.2.2 + 2 ^ (p.1 - 1) - p.2.1 / 2, p.1, .nil, []⟩

/-- Overflow 42 of the orbit.  Overflow 40 leaves a counter `C` less than `Y / 2`, so that the subtraction reaches the new top
digit, which the window cannot follow. -/
def start : BlockQueue.St Bool := ofConf ((orbit 42).getD (0, 0, 0))

theorem start_at : start.Ok ∧ At start.fl start.N start.n := by
  obtain ⟨⟨M, Y, C⟩, ho, h1, h2, h3⟩ :
      ∃ p, orbit 42 = some p ∧ p.2.1 / 2 ≤ p.2.2 ∧ 2 * p.2.2 ≤ 2 ^ (p.1 - 1) ∧ 3 ≤ p.1 := by
    have h : (orbit 42).any (fun p => p.2.1 / 2 ≤ p.2.2 ∧ 2 * p.2.2 ≤ 2 ^ (p.1 - 1) ∧ 3 ≤ p.1) = true := by
      decide +kernel
    cases e : orbit 42 with
    | none => rw [e] at h; cases h
    | some p => rw [e] at h; exact ⟨p, rfl, by simpa using h⟩
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2
  have hp := pow_succ' n
  have hp0 := pow_pos' n
  unfold start
  rw [ho]
  refine ⟨⟨?_, by trivial, by simp [ofConf, St.q, Q.app, Q.len]⟩, 42, Y, C, ho, ?_, rfl, h1, h2⟩
  · show C + 2 ^ n - Y / 2 < 2 ^ (n + 1); omega
  · simp [ofConf, St.N, St.q, Q.app, Q.val]

/-- `k` overflows from there; the answer says whether `M` is more than `n` then. -/
def far (k n : Nat) : Bool :=
  match BlockQueue.run loc k start with
  | some s => decide (n + 2 ≤ s.n)
  | none => false

theorem runs_of_far {k n : Nat} (h : far k n = true) : ∀ s, s ≤ 2 ^ n → ∃ c, steps s init = some c := by
  unfold far at h
  split at h
  · rename_i s hs
    have hn := of_decide_eq_true h
    obtain ⟨-, i, Y, C, ho, -, -, h1, h2⟩ := run_sound loc_sound k start s start_at.1 start_at.2 hs
    obtain ⟨m, hm⟩ : ∃ m, s.n = m + 2 := ⟨s.n - 2, by omega⟩
    have h3 : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := pow_pos' n
    rw [hm, pow_succ', pow_succ'] at h2
    intro t ht
    refine runs_of_orbit ho t ?_
    rw [hm, Nat.add_sub_cancel, pow_succ', pow_succ']
    omega
  · cases h

/-- 3,000 overflows by the kernel alone. -/
theorem far_kernel : far 2958 250000 = true := by decide +kernel

/-- **No halt in the first `2^250000` steps**, kernel only. -/
theorem no_halt_queue : ∀ s, s ≤ 2 ^ 250000 → ∃ c, steps s init = some c := runs_of_far far_kernel

end H132322

#print axioms H132322.no_halt_queue
