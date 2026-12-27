import Uni

/-!
# Looks wipe a block, whatever its length

A block `zblk m v` that gets looks in `C` is cleared from its lowest digit up: a digit 0 lets the look through to the digits
above, a digit 1 takes two looks, a digit 2 takes one and adds 4 to the digits above. `Wipes m v c e` says that `c` looks turn
`zblk m v` into `zblk m 0` and pass `e` visits in `E` on to the tape behind (and nothing else).

* `wipes_ex`: every `v < 3^m` is wiped by some `c ≤ 2 m` looks, with `e ≤ 4 m`;
* `wipes_low`: if `v ≤ 3^j + 5` with `j + 4 ≤ m`, then `e` is 0 or 5. The 5 is the glider: 5 (digits `2 1`) moves up one digit per
  look and leaves the block at its top.

`block_EC` and `block_CE` put this together with counting (`zcount_all`): what a block does to long runs of visits.
-/

namespace Trio

open TM

/-- `n` visits in `s`. -/
abbrev rp (n : Nat) (s : St) : List St := List.replicate n s

theorem rp_add (a b : Nat) (s : St) : rp (a + b) s = rp a s ++ rp b s := (List.replicate_append_replicate).symm

def Wipes (m v c e : Nat) : Prop :=
  ∀ X Y : Tape, ZAns (rp e .E) X Y → ZAns (rp c .C) (zblk m v X) (zblk m 0 Y)

theorem pow3_succ (m : Nat) : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]

theorem pow3_pos (m : Nat) : 0 < 3 ^ m := Nat.pow_pos (by decide)

theorem zblk_succ (m v d r : Nat) (hd : v % 3 = d) (hr : v / 3 = r) (X : Tape) :
    zblk (m + 1) v X = app (zd d) (zblk m r X) := by subst hd; subst hr; rfl

theorem pass0 (n : Nat) : ∀ {X Y : Tape}, ZAns (rp n .C) X Y → ZAns (rp n .C) (app (zd 0) X) (app (zd 0) Y) :=
  fun h => zpass_all 1 n h

theorem wipes_zero (m : Nat) : Wipes m 0 0 0 := fun X Y h => by cases zans_nil h; exact .nil _

theorem wipes_0 {m v r c e : Nat} (hd : v % 3 = 0) (hr : v / 3 = r) (h : Wipes m r c e) : Wipes (m + 1) v c e := by
  intro X Y hz
  rw [zblk_succ m v _ _ hd hr]
  exact pass0 _ (h X Y hz)

theorem wipes_1 {m v r c e : Nat} (hd : v % 3 = 1) (hr : v / 3 = r) (h : Wipes m r c e) : Wipes (m + 1) v (c + 2) e := by
  intro X Y hz
  rw [zblk_succ m v _ _ hd hr]
  exact .cons look_one (.cons look_hole (pass0 _ (h X Y hz)))

theorem wipes_2 {m v r q r' c e : Nat} (hd : v % 3 = 2) (hr : v / 3 = r) (hv : r < 3 ^ m)
    (hq : (r + 4) / 3 ^ m = q) (hr' : (r + 4) % 3 ^ m = r') (h : Wipes m r' c e) :
    Wipes (m + 1) v (c + 1) (q + e) := by
  intro X Y hz
  rw [zblk_succ m v _ _ hd hr]
  rw [rp_add] at hz
  obtain ⟨X1, h1, h2⟩ := zans_append _ hz
  have h4 := zcount_all m 4 r hv (by rw [hq]; exact h1)
  rw [hr'] at h4
  obtain ⟨_, _, a1, h4⟩ := zans_cons h4
  obtain ⟨_, _, a2, h4⟩ := zans_cons h4
  obtain ⟨_, _, a3, h4⟩ := zans_cons h4
  obtain ⟨_, _, a4, h4⟩ := zans_cons h4
  cases zans_nil h4
  exact .cons (look_two a1 a2 a3 a4) (pass0 _ (h X1 Y h2))

/-- The glider: `2 1` moves up one digit per look and leaves the top with 5 visits in `E`. -/
theorem wipes_glider (m : Nat) : Wipes (m + 2) 5 (m + 2) 5 := by
  induction m with
  | zero =>
    exact wipes_2 (q := 1) (r' := 2) (c := 1) (e := 4) (by decide) rfl (by decide) (by decide) (by decide)
      (wipes_2 (q := 4) (r' := 0) (c := 0) (e := 0) (by decide) rfl (by decide) (by decide) (by decide) (wipes_zero 0))
  | succ m ih =>
    have hm := pow3_succ m
    have hm' : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow3_succ (m + 1)
    have := pow3_pos m
    have hlt : 5 < 3 ^ (m + 2) := by omega
    have := wipes_2 (m := m + 2) (v := 5) (q := 0) (r' := 5) (by decide) rfl (by omega) (Nat.div_eq_of_lt hlt)
      (Nat.mod_eq_of_lt hlt) ih
    rwa [Nat.zero_add] at this

theorem wipes_ex (m : Nat) : ∀ v, v < 3 ^ m → ∃ c e, c ≤ 2 * m ∧ e ≤ 4 * m ∧ Wipes m v c e := by
  induction m with
  | zero => intro v hv; have : v = 0 := by simpa using hv
            subst this; exact ⟨0, 0, Nat.le_refl _, Nat.le_refl _, wipes_zero 0⟩
  | succ m ih =>
    intro v hv
    have hp := pow3_succ m
    have h0 := pow3_pos m
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h | h | h
    · obtain ⟨c, e, hc, he, hw⟩ := ih (v / 3) (by omega)
      exact ⟨c, e, by omega, by omega, wipes_0 h rfl hw⟩
    · obtain ⟨c, e, hc, he, hw⟩ := ih (v / 3) (by omega)
      exact ⟨c + 2, e, by omega, by omega, wipes_1 h rfl hw⟩
    · obtain ⟨c, e, hc, he, hw⟩ := ih ((v / 3 + 4) % 3 ^ m) (Nat.mod_lt _ h0)
      have hq : (v / 3 + 4) / 3 ^ m ≤ 4 := by
        apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul h0]; omega
      exact ⟨c + 1, _, by omega, by omega, wipes_2 h rfl (by omega) rfl rfl hw⟩

/-- Digits 0 at the top can be counted as part of the tape behind. -/
theorem zblk_ext (r m : Nat) : ∀ (v : Nat) (X : Tape), v < 3 ^ m → zblk (m + r) v X = zblk m v (zblk r 0 X) := by
  induction m with
  | zero => intro v X hv; have : v = 0 := by simpa using hv
            subst this; rw [Nat.zero_add]; rfl
  | succ m ih =>
    intro v X hv
    have := pow3_succ m
    rw [Nat.succ_add]
    show app (zd (v % 3)) (zblk (m + r) (v / 3) X) = app (zd (v % 3)) (zblk m (v / 3) (zblk r 0 X))
    rw [ih _ _ (by omega)]

/-- A wipe that lets nothing out stays one when the block gets digits 0 at its top. -/
theorem wipes_extend {m v c : Nat} (r : Nat) (hv : v < 3 ^ m) (h : Wipes m v c 0) : Wipes (m + r) v c 0 := by
  intro X Y hz
  cases zans_nil hz
  rw [zblk_ext r m v X hv, zblk_ext r m 0 X (pow3_pos m)]
  exact h _ _ (.nil _)

theorem wipes_small : ∀ v, v ≤ 6 → v ≠ 5 → ∃ c, c ≤ 8 ∧ Wipes 4 v c 0 := by
  have w0 := wipes_zero
  have a1 : Wipes 1 1 2 0 := wipes_1 rfl rfl (w0 0)
  have a2 : Wipes 2 1 2 0 := wipes_1 rfl rfl (w0 1)
  have a3 : Wipes 3 1 2 0 := wipes_1 rfl rfl (w0 2)
  have a4 : Wipes 4 1 2 0 := wipes_1 rfl rfl (w0 3)
  have b2 : Wipes 2 4 4 0 := wipes_1 rfl rfl a1
  have b3 : Wipes 3 4 4 0 := wipes_1 rfl rfl a2
  have b4 : Wipes 4 4 4 0 := wipes_1 rfl rfl a3
  have c3 : Wipes 3 2 5 0 := wipes_2 (q := 0) (r' := 4) rfl rfl (by decide) (by decide) (by decide) b2
  have c4 : Wipes 4 2 5 0 := wipes_2 (q := 0) (r' := 4) rfl rfl (by decide) (by decide) (by decide) b3
  intro v hv h5
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 6) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, by decide, w0 4⟩
  · exact ⟨_, by decide, a4⟩
  · exact ⟨_, by decide, c4⟩
  · exact ⟨_, by decide, wipes_0 rfl rfl a3⟩
  · exact ⟨_, by decide, b4⟩
  · exact ⟨_, by decide, wipes_0 rfl rfl c3⟩

/-- **A value below the top digits is wiped with nothing, or with the glider, going out.** -/
theorem wipes_low (r j : Nat) : ∀ v, v ≤ 3 ^ j + 5 →
    ∃ c e, c ≤ 2 * (j + (r + 4)) ∧ (e = 0 ∨ e = 5) ∧ Wipes (j + (r + 4)) v c e := by
  induction j with
  | zero =>
    intro v hv
    rw [Nat.zero_add]
    by_cases h5 : v = 5
    · subst h5; exact ⟨_, _, by omega, .inr rfl, wipes_glider (r + 2)⟩
    · obtain ⟨c, hc, hw⟩ := wipes_small v (by simpa using hv) h5
      have hv6 : v ≤ 6 := by simpa using hv
      refine ⟨c, 0, by omega, .inl rfl, ?_⟩
      rw [Nat.add_comm r 4]
      exact wipes_extend r (by omega) hw
  | succ j ih =>
    intro v hv
    have hp := pow3_succ j
    have h0 := pow3_pos j
    have hle : 3 ^ j * 9 ≤ 3 ^ (j + (r + 4)) := by
      rw [Nat.pow_add]; apply Nat.mul_le_mul_left
      have : (3:Nat) ^ (r + 4) = 3 ^ r * 81 := by rw [Nat.pow_add]
      have := pow3_pos r; omega
    rw [Nat.succ_add]
    show ∃ c e, _ ∧ _ ∧ Wipes (j + (r + 4) + 1) v c e
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h | h | h
    · obtain ⟨c, e, hc, he, hw⟩ := ih (v / 3) (by omega)
      exact ⟨c, e, by omega, he, wipes_0 h rfl hw⟩
    · obtain ⟨c, e, hc, he, hw⟩ := ih (v / 3) (by omega)
      exact ⟨c + 2, e, by omega, he, wipes_1 h rfl hw⟩
    · obtain ⟨c, e, hc, he, hw⟩ := ih (v / 3 + 4) (by omega)
      have hlt : v / 3 + 4 < 3 ^ (j + (r + 4)) := by omega
      have := wipes_2 (q := 0) h rfl (by omega) (Nat.div_eq_of_lt hlt) (Nat.mod_eq_of_lt hlt) hw
      rw [Nat.zero_add] at this
      exact ⟨c + 1, e, by omega, he, this⟩

/-- `n ≥ c` looks: the block is wiped and the rest of the looks go on. -/
theorem wipes_run {m v c e n : Nat} (h : Wipes m v c e) (hn : c ≤ n) {X Y : Tape}
    (hz : ZAns (rp e .E ++ rp (n - c) .C) X Y) : ZAns (rp n .C) (zblk m v X) (zblk m 0 Y) := by
  obtain ⟨X1, h1, h2⟩ := zans_append _ hz
  have e1 : rp n .C = rp c .C ++ rp (n - c) .C := by rw [← rp_add, Nat.add_sub_cancel' hn]
  rw [e1]
  exact zans_concat (h _ _ h1) (zpass_all m _ h2)

end Trio
