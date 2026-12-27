import Orbit2

/-!
# Millions of phases at once: the run of 1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB--- in blocks

While a counter runs down, z is odd, z = 2y + 1, and one phase is `g y` = (3y + 2)/2 (y even) or (3y - 1)/2 (y odd, a
tick of the counter).  `it n y` is n such phases with the number of ticks.  Adding 2^n q to y adds 3^n q to the
result and leaves the ticks alone (`it_split`), so 2^i phases need only the low 2^i bits of y: `blk` does them by
halving, with one multiplication by 3^(2^(i-1)) per half, which makes a long run cost little more than writing down
its last number.  `jump` applies `blk` to a state of Orbit2.lean for the largest power of two that the counter is
sure to survive, and `run3` alternates it with single phases (`next3`: the rules of Orbit2.lean and the two cycle
ends sp10, sp11 that come after phase 1,000,000).  All of it is proved equal to going phase by phase
(`run3_sound`).  py/blockiter.py is the same program with the machine itself at the cycle ends.  Written by hand.
-/

namespace H53125

open TM

/-- One phase on y = (z - 1)/2 while a counter runs. -/
def g (y : Nat) : Nat := if y % 2 = 0 then (3 * y + 2) / 2 else (3 * y - 1) / 2

/-- n phases on y, with the number of ticks (odd y). -/
def it : Nat → Nat → Nat × Nat
  | 0, y => (y, 0)
  | n + 1, y => ((it n (g y)).1, (it n (g y)).2 + y % 2)

theorem g_split (q y : Nat) : g (2 * q + y) = 3 * q + g y := by
  unfold g; split <;> split <;> omega

theorem it_split (n q y : Nat) : it n (2 ^ n * q + y) = (3 ^ n * q + (it n y).1, (it n y).2) := by
  induction n generalizing q y with
  | zero => simp [it]
  | succ n ih =>
    have e : 2 ^ (n + 1) * q + y = 2 * (2 ^ n * q) + y := by rw [Nat.pow_succ]; ac_rfl
    have e2 : 3 * (2 ^ n * q) + g y = 2 ^ n * (3 * q) + g y := by ac_rfl
    have e3 : 3 ^ n * (3 * q) = 3 ^ (n + 1) * q := by rw [Nat.pow_succ]; ac_rfl
    have m : (2 * (2 ^ n * q) + y) % 2 = y % 2 := by omega
    simp only [it]
    rw [e, g_split, e2, ih, m, e3]

theorem it_add (m n y : Nat) : it (m + n) y = ((it n (it m y).1).1, (it m y).2 + (it n (it m y).1).2) := by
  induction m generalizing y with
  | zero => simp [it]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [it]
    rw [ih]
    exact Prod.ext rfl (by dsimp only; omega)

theorem it_ticks (n y : Nat) : (it n y).2 ≤ n := by
  induction n generalizing y with
  | zero => simp [it]
  | succ n ih => have := ih (g y); simp only [it]; omega

/-- Eight phases on y < 256, sixteen bits for each y: a number, so that Lean's kernel looks a result up with a shift. -/
def tabR : Nat :=
  0x199f199f194e194e1924192418e518e518c718c718881888185b185b180d180d17fb17fb17b917b917831783174417441729172916ed16ed16c616c616751675166616661615161515ee15ee15af15af15941594155815581522152214e014e014c814c814801480145014501414141413f013f013b713b7138d138d133c133c1333133312e212e212bb12bb127f127f125b125b1222122211ef11ef11a711a711921192114d114d1117111710de10de10c310c310841084105a105a100910090ffd0ffd0fac0fac0f820f820f490f490f2e0f2e0eef0eef0eb90eb90e740e740e620e620e170e170dea0dea0dab0dab0d8a0d8a0d4b0d4b0d240d240cd30cd30ccd0ccd0c7c0c7c0c550c550c160c160bf50bf50bb60bb60b890b890b3e0b3e0b2c0b2c0ae70ae70ab10ab10a720a720a570a570a1e0a1e09f409f409a309a30997099709460946091c091c08dd08dd08c208c20889088908530853080e080e07f907f907b107b1077e077e074507450721072106e506e506be06be066d066d066406640613061305e905e905b005b0058c058c055005500520052004d804d804c004c0047e047e04480448040c040c03f103f103b203b2038b038b033a033a032b032b02da02da02b302b302770277025c025c021d021d01e701e701a501a501930193014501450118011800d900d900bb00bb007c007c0052005200010001

/-- The ticks of these eight phases, four bits for each y. -/
def tabC : Nat :=
  0x1043435432433276433254654343215432654354323254434354545465434376326543435432546543547654324343763265654321325465325443545465437621543243435443653243657654323265215454654321435432436543545432652154543243434354544365654354326543765454324365542165546543545487

theorem tab8 : ∀ l < 256, (tabR >>> (16 * l)) % 65536 = (it 8 l).1 ∧ (tabC >>> (4 * l)) % 16 = (it 8 l).2 := by
  decide +kernel

/-- Eight phases by the tables. -/
theorem it_eight (y : Nat) : it 8 y =
    (6561 * (y >>> 8) + (tabR >>> (16 * (y % 256))) % 65536, (tabC >>> (4 * (y % 256))) % 16) := by
  obtain ⟨h1, h2⟩ := tab8 (y % 256) (Nat.mod_lt _ (by decide))
  rw [h1, h2, Nat.shiftRight_eq_div_pow]
  have h := it_split 8 (y / 2 ^ 8) (y % 256)
  rwa [Nat.div_add_mod] at h

/-- The powers used by a block: (h, 3^h) for h = 2^(i-1), ..., 16, 8. -/
abbrev Tab := List (Nat × Nat)

/-- The number of phases of a block with this table. -/
def len : Tab → Nat
  | [] => 8
  | (h, _) :: _ => 2 * h

def Ok : Tab → Prop
  | [] => True
  | (h, p) :: t => h = len t ∧ p = 3 ^ h ∧ Ok t

/-- `len T` phases on y, by halving. -/
def blk : Tab → Nat → Nat × Nat
  | [], y => (6561 * (y >>> 8) + (tabR >>> (16 * (y % 256))) % 65536, (tabC >>> (4 * (y % 256))) % 16)
  | (h, p) :: t, y =>
    match blk t (y % 2 ^ h) with
    | (r, c) =>
      let m := p * (y >>> h) + r
      match blk t (m % 2 ^ h) with
      | (r', c') => (p * (m >>> h) + r', c + c')

theorem blk_half {h p : Nat} (hp : p = 3 ^ h) (y : Nat) :
    it h y = (p * (y >>> h) + (it h (y % 2 ^ h)).1, (it h (y % 2 ^ h)).2) := by
  rw [Nat.shiftRight_eq_div_pow, hp, ← it_split, Nat.div_add_mod]

theorem blk_eq (T : Tab) (h : Ok T) (y : Nat) : blk T y = it (len T) y := by
  induction T generalizing y with
  | nil => exact (it_eight y).symm
  | cons a t ih =>
    obtain ⟨k, p⟩ := a
    obtain ⟨hk, hp, ht⟩ := h
    simp only [blk, len]
    rw [ih ht, ih ht, ← hk, show 2 * k = k + k by omega, it_add]
    rw [blk_half hp y]
    dsimp only
    rw [blk_half hp (p * (y >>> k) + (it k (y % 2 ^ k)).1)]

/-- The table for blocks of 8 · 2^i phases, by squaring. -/
def tab : Nat → Tab
  | 0 => []
  | i + 1 => match tab i with
    | [] => [(8, 6561)]
    | (h, p) :: t => (2 * h, p * p) :: (h, p) :: t

theorem tab_ok : ∀ i, Ok (tab i)
  | 0 => trivial
  | i + 1 => by
    have h := tab_ok i
    unfold tab
    split
    · exact ⟨rfl, rfl, trivial⟩
    · rename_i k p t e
      rw [e] at h
      refine ⟨rfl, ?_, h⟩
      rw [h.2.1, ← Nat.pow_add]; congr 1; omega

/-- The largest block of the table with at most a phases (a ≥ 8). -/
def pick (a : Nat) : Tab → Tab
  | [] => []
  | (h, p) :: t => if 2 * h ≤ a then (h, p) :: t else pick a t

theorem pick_ok (a : Nat) (ha : 8 ≤ a) (T : Tab) (h : Ok T) : Ok (pick a T) ∧ len (pick a T) ≤ a := by
  induction T with
  | nil => exact ⟨trivial, ha⟩
  | cons x t ih =>
    obtain ⟨k, p⟩ := x
    unfold pick
    split
    · exact ⟨h, ‹_›⟩
    · exact ih h.2.2

/-! ## Single phases -/

/-- The cycle ends met between phase 1,000,000 and phase 327,320,227 that Orbit2.lean does not have. -/
def rSpecial2 (x : S) : Option S :=
  match x with
  | ⟨.c1, [false, true, false, false, false, true, false, false, true], 0, b + 1, z⟩ =>
      if3 z ⟨.s2, [false, true], 3 * b + 14, 0, 3 * (z + 1) / 2⟩
  | ⟨.c1, [false, true], 0, b + 1, z⟩ => if3 z ⟨.s2, [], 3 * b + 11, 0, 3 * (z + 1) / 2⟩
  | _ => none

theorem rSpecial2_sound (x y : S) (h : rSpecial2 x = some y) : Good x y := by
  unfold rSpecial2 at h
  split at h
  · obtain ⟨hc, rfl⟩ := if3_some h; exact mk3 hc (phase_sp10 _) (by dsimp only at hc ⊢; omega)
  · obtain ⟨hc, rfl⟩ := if3_some h; exact mk3 hc (phase_sp11 _) (by dsimp only at hc ⊢; omega)
  · cases h

def next3 (x : S) : Option S := (next2 x).orElse fun _ => rSpecial2 x

/-- y follows x on the run, at least y.z - x.z steps later. -/
def Reach (x y : S) : Prop := ∃ s, y.z ≤ s + x.z ∧ steps s (cfg2 x) = some (cfg2 y)

theorem Reach.refl (x : S) : Reach x x := ⟨0, by omega, rfl⟩

theorem Reach.trans {x y w : S} (h1 : Reach x y) (h2 : Reach y w) : Reach x w := by
  obtain ⟨s, hs, h⟩ := h1
  obtain ⟨s', hs', h'⟩ := h2
  exact ⟨s + s', by omega, steps_seq H53125.trans h h'⟩

theorem Good.reach {x y : S} (h : Good x y) : Reach x y := by
  obtain ⟨s, hs, h⟩ := h; exact ⟨s, by omega, h⟩

theorem next3_sound (x y : S) (h : next3 x = some y) : Good x y := by
  unfold next3 at h
  cases h1 : next2 x with
  | some y' => rw [h1] at h; cases h; exact next2_sound x _ h1
  | none => rw [h1] at h; exact rSpecial2_sound x y h

/-! ## Blocks of phases -/

theorem g_ge {y : Nat} (h : 4 ≤ y) : 4 ≤ g y := by unfold g; split <;> omega

theorem c1_even (p : List Bool) (a b y : Nat) (hy : 4 ≤ y) (e : y % 2 = 0) (k : K2) (hk : k ≠ .s2) :
    Reach ⟨k, p, a, b, 2 * y + 1⟩ ⟨k, p, a, b, 2 * g y + 1⟩ := by
  apply Good.reach
  apply rKeep_sound
  unfold rKeep
  rw [ite_eq_left ⟨by dsimp only; omega, by dsimp only; omega, fun h => hk h.1⟩]
  congr 2
  unfold g; rw [ite_eq_left e]; dsimp only; omega

theorem c1_odd (p : List Bool) (a b y : Nat) (hy : 4 ≤ y) (e : ¬ y % 2 = 0) :
    Reach ⟨.c1, p, a + 1, b, 2 * y + 1⟩ ⟨.c1, p, a, b + 1, 2 * g y + 1⟩ := by
  apply Good.reach
  apply rTick_sound
  unfold rTick if3
  dsimp only
  rw [ite_eq_left (by omega)]
  congr 2
  unfold g; rw [ite_eq_right e]; omega

theorem c3_odd (p : List Bool) (a b y : Nat) (hy : 4 ≤ y) (e : ¬ y % 2 = 0) :
    Reach ⟨.c3, p, a + 5, b, 2 * y + 1⟩ ⟨.c3, p, a + 1, b + 2, 2 * g y + 1⟩ := by
  apply Good.reach
  apply rTick_sound
  unfold rTick if3
  dsimp only
  rw [ite_eq_left (by omega)]
  congr 2
  unfold g; rw [ite_eq_right e]; omega

theorem c1_run (p : List Bool) (n : Nat) : ∀ a b y, 4 ≤ y → n ≤ a →
    Reach ⟨.c1, p, a, b, 2 * y + 1⟩ ⟨.c1, p, a - (it n y).2, b + (it n y).2, 2 * (it n y).1 + 1⟩ := by
  induction n with
  | zero => intro a b y _ _; exact Reach.refl _
  | succ n ih =>
    intro a b y hy ha
    by_cases e : y % 2 = 0
    · have h := (c1_even p a b y hy e .c1 (by decide)).trans (ih a b (g y) (g_ge hy) (by omega))
      simpa only [it, e, Nat.add_zero] using h
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have h := (c1_odd p a b y hy e).trans (ih a (b + 1) (g y) (g_ge hy) (by omega))
      have o : y % 2 = 1 := by omega
      simp only [it, o]
      rwa [show a + 1 - ((it n (g y)).2 + 1) = a - (it n (g y)).2 by omega,
        show b + ((it n (g y)).2 + 1) = b + 1 + (it n (g y)).2 by omega]

theorem c3_run (p : List Bool) (n : Nat) : ∀ a b y, 4 ≤ y → 4 * n + 1 ≤ a →
    Reach ⟨.c3, p, a, b, 2 * y + 1⟩ ⟨.c3, p, a - 4 * (it n y).2, b + 2 * (it n y).2, 2 * (it n y).1 + 1⟩ := by
  induction n with
  | zero => intro a b y _ _; exact Reach.refl _
  | succ n ih =>
    intro a b y hy ha
    by_cases e : y % 2 = 0
    · have h := (c1_even p a b y hy e .c3 (by decide)).trans (ih a b (g y) (g_ge hy) (by omega))
      simpa only [it, e, Nat.add_zero] using h
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 5 := ⟨a - 5, by omega⟩
      have h := (c3_odd p a b y hy e).trans (ih (a + 1) (b + 2) (g y) (g_ge hy) (by omega))
      have o : y % 2 = 1 := by omega
      simp only [it, o]
      rwa [show a + 5 - 4 * ((it n (g y)).2 + 1) = a + 1 - 4 * (it n (g y)).2 by omega,
        show b + 2 * ((it n (g y)).2 + 1) = b + 2 + 2 * (it n (g y)).2 by omega]

/-- A block of phases where a counter is long enough, one phase otherwise. -/
def jump (T : Tab) (x : S) : Option S :=
  match x with
  | ⟨.c1, p, a, b, z⟩ =>
    if 8 ≤ a ∧ 9 ≤ z ∧ z % 2 = 1 then
      match blk (pick a T) (z / 2) with
      | (y, c) => some ⟨.c1, p, a - c, b + c, 2 * y + 1⟩
    else next3 x
  | ⟨.c3, p, a, b, z⟩ =>
    if 33 ≤ a ∧ 9 ≤ z ∧ z % 2 = 1 then
      match blk (pick ((a - 1) / 4) T) (z / 2) with
      | (y, c) => some ⟨.c3, p, a - 4 * c, b + 2 * c, 2 * y + 1⟩
    else next3 x
  | _ => next3 x

theorem jump_sound (T : Tab) (hT : Ok T) (x y : S) (h : jump T x = some y) : Reach x y := by
  unfold jump at h
  split at h
  · rename_i p a b z
    split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := pick_ok a (by omega) T hT
      rw [blk_eq _ h1] at h
      cases h
      have := c1_run p (len (pick a T)) a b (z / 2) (by omega) h2
      rwa [show 2 * (z / 2) + 1 = z by omega] at this
    · exact (next3_sound _ _ h).reach
  · rename_i p a b z
    split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := pick_ok ((a - 1) / 4) (by omega) T hT
      rw [blk_eq _ h1] at h
      cases h
      have := c3_run p (len (pick ((a - 1) / 4) T)) a b (z / 2) (by omega) (by omega)
      rwa [show 2 * (z / 2) + 1 = z by omega] at this
    · exact (next3_sound _ _ h).reach
  · exact (next3_sound _ _ h).reach

/-- n jumps. -/
def run3 (T : Tab) : Nat → S → Option S
  | 0, x => some x
  | n + 1, x => match jump T x with
    | some y => run3 T n y
    | none => none

theorem run3_sound (T : Tab) (hT : Ok T) (n : Nat) (x y : S) (h : run3 T n x = some y) : Reach x y := by
  induction n generalizing x with
  | zero => cases h; exact Reach.refl _
  | succ n ih =>
    unfold run3 at h
    cases hx : jump T x with
    | none => rw [hx] at h; cases h
    | some x' => rw [hx] at h; exact (jump_sound T hT x x' hx).trans (ih x' h)

/-- If n jumps from blank tape lead to a z of at least N, the machine runs for at least N steps. -/
theorem bound3 {i n N : Nat} (h : (run3 (tab i) n y0).any (fun y => decide (N ≤ y.z)) = true) :
    ∃ s c, N ≤ s ∧ steps s init = some c := by
  cases hy : run3 (tab i) n y0 with
  | none => rw [hy] at h; cases h
  | some y =>
    rw [hy] at h
    simp only [Option.any_some, decide_eq_true_eq] at h
    obtain ⟨s, hs, h2⟩ := run3_sound _ (tab_ok i) n y0 y hy
    exact ⟨457 + s, cfg2 y, by simp [y0] at hs; omega, steps_seq trans blank_y0 h2⟩

end H53125
