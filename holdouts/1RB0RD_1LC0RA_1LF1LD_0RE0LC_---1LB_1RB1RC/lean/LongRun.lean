import Twin132695
import Powers

/-!
# Long proved runs of 1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC and of its twin

Each of the two machines comes, after its first converting end event, to a counter that begins with a long row of ones
(8,072,508,832 and 410,922 of them).  `Powers.lean` shows that 2^j further sweeps stop inside that row, all but the
first, and the first one stops in the digits behind it.  `main_long` and `twin_long` turn a successful `check` into a
run from blank tape of at least 3·2^j·(2^j - 1) steps.  Here j = 56; `LongRunFar.lean` has j = 96.
-/

namespace H74982

open TM

theorem at_least {a b : Nat} {c : Config} {d : Config} (h : steps b c = some d) (hab : a ≤ b) :
    ∃ e, steps a c = some e := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  exact steps_le trans h

/-- 1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC, with the first m ones followed in the table. -/
theorem main_long (j m k N : Nat) (g : Q) (h : check j m g = true) (hm : 8072508832 = m + 3 * k)
    (ht : (trW [g] (false :: (cind .a Y0 ++ [true]))).2 = []) (hN : N ≤ 3 * ((2 ^ j - 1) * 2 ^ j)) :
    ∃ c, steps N init = some c := by
  obtain ⟨s1, h1⟩ := second_arrival
  obtain ⟨s2, c, hs, h2⟩ := row_steps j m k g Y0 (cons true blank) h ht
  rw [hm] at h1
  exact at_least (steps_seq trans h1 h2) (by omega)

/-- 1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC, the twin. -/
theorem twin_long (j m k N : Nat) (g : Q) (h : check j m g = true) (hm : 410922 = m + 3 * k)
    (ht : (trW [g] (false :: (cind .a YT ++ [true]))).2 = []) (hN : N ≤ 3 * ((2 ^ j - 1) * 2 ^ j)) :
    ∃ c, TM.steps H132695.trans N (blankCfg H132695.St.A) = some c := by
  obtain ⟨s1, -, h1⟩ := evrun_reach _ _ _ twin_conversion
  obtain ⟨s2, c, hs, h2⟩ := row_steps j m k g YT (cons true blank) h ht
  have e : afterT.cfg = arrival 1 (convDigits (m + 3 * k) YT) (cons true blank) := by rw [← hm]; rfl
  rw [e] at h1
  obtain ⟨d, hd⟩ := at_least (steps_seq trans twin_arrival (steps_seq trans h1 h2)) (a := N) (by omega)
  replace hd : TM.steps trans N (mir H132695.toSt (blankCfg H132695.St.A)) = some d := by rw [twin_blank]; exact hd
  rw [mirror_steps H132695.is_mirror] at hd
  cases hc : TM.steps H132695.trans N (blankCfg H132695.St.A) with
  | none => rw [hc] at hd; cases hd
  | some c' => exact ⟨c', rfl⟩

/-- 1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC does not halt in the first 10^34 steps from blank tape. -/
theorem long_run : ∃ c, steps (10 ^ 34) init = some c :=
  main_long 56 181 2690836217 _ .b (by native_decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- 1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC does not halt in the first 10^34 steps from blank tape. -/
theorem twin_long_run : ∃ c, TM.steps H132695.trans (10 ^ 34) (blankCfg H132695.St.A) = some c :=
  twin_long 56 180 136914 _ .a (by native_decide) (by decide) (by decide +kernel) (by decide +kernel)

end H74982
