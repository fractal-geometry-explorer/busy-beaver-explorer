import Bound
import Words

/-!
# What stands behind the long block once the first one has filled

`../tailsys.py` found a closed list of 411 forms for the tape behind the new long block of the third machine. Here is a proof.
In every width that tape gets `E^g C^n` with `g` 0 or 5 and `n` large (`Wipe.lean`), and `Behind B N` lists what it can be:

* a counter of at most 3 digits and the last block (`Width.lean`, `tail_ok`): such a pair keeps its form for good;
* a word of 22 cells and the last block, showing 0: the word holds a counter of 4 digits (`A2`, 81 words) or a counter of
  2 digits and one of three words (`A3`, 27 words);
* the counter of 2 digits with one of two other words (`As`, 18 words): the last block counts, and shows a long number;
* a counter of 1 digit and `(011)^5` (`A4`, 3 words), the last block, showing 0, and then nothing or one more counter of 4 digits with
  a last block of its own (`End`). This form too stays for good.

In place of the remainders of `n` the proof uses that the lists are closed under single looks. The first visits of a width (`E^g C^18`)
are computed for each of the words, on the word and on the lowest 8 digits of the last block (`ck2`, `ck3`, `ck4`, all by the kernel); all looks
after them keep the word in one list, where they send on only looks or only visits in `E`, at a known rate.
-/

namespace Trio

open TM

def A1 : List (List Bool) := (List.range 27).map fun v => U ++ (zw 3 v ++ (U ++ zd 0))
def A2 : List (List Bool) := (List.range 81).map fun v => U ++ (zw 4 v ++ U)
def A3 : List (List Bool) := (List.range 9).flatMap fun v =>
  [bits [0,1,1,0,0,1,1,1,0,1,1], bits [0,1,1,0,0,0,0,1,0,1,1], bits [0,1,1,0,0,0,1,1,0,1,1]].map fun w => U ++ (zw 2 v ++ w)
def As : List (List Bool) := (List.range 9).flatMap fun v =>
  [bits [0,1,1,1,1,0,1,1,0,1,1], bits [0,0,0,1,1,0,1,1,0,1,1]].map fun w => U ++ (zw 2 v ++ w)
def A4 : List (List Bool) := (List.range 3).map fun v => U ++ (zw 1 v ++ (U ++ (U ++ (U ++ (U ++ U)))))

/-- The lowest 8 digits of the last block, all 0. -/
def z8 : List Dg := List.replicate 8 .z0

/-- The visits `o` and 20 looks leave the digits 0 and send on `C^i`, `i ≤ 80`. -/
def zeroed (o : List St) : Bool := match runB (o ++ rp 20 .C) z8 with
  | some (ds, o') => ds == z8 && o' == rp o'.length .C && decide (o'.length ≤ 80)
  | none => false

/-- The visits `o` leave the digits showing 8 and send on `C^i`, `i ≤ 80`. -/
def eight (o : List St) : Bool := match runB o z8 with
  | some (ds, o') => ds == .z2 :: .z2 :: List.replicate 6 .z0 && o' == rp o'.length .C && decide (o'.length ≤ 80)
  | none => false

def ck (S : List (List Bool)) (p : List Bool → List St → Bool) : Bool := S.all fun w => [0, 5].all fun g =>
  match wrun (rp g .E ++ rp 18 .C) w with
  | some (w', o) => p w' o
  | none => false

theorem ck_ok {S : List (List Bool)} {p : List Bool → List St → Bool} (h : ck S p = true) {w : List Bool} (hw : w ∈ S) {g : Nat}
    (hg : g = 0 ∨ g = 5) : ∃ w' o, wrun (rp g .E ++ rp 18 .C) w = some (w', o) ∧ p w' o = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp h w hw) g (by rcases hg with rfl | rfl <;> decide)
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

theorem ck2 : ck (A2 ++ A3) (fun w o => A1.contains w && zeroed o || (A2.contains w && zeroed o || (A3.contains w && zeroed o ||
    As.contains w && eight o))) = true := by decide +kernel

/-- `E^a`, or `E^a C^b`, with `a ≤ 22`. -/
theorem ck3 : ck As (fun w o => As.contains w && (o == rp o.length .E && decide (o.length ≤ 22)) ||
    A4.contains w && (List.range 23).any fun a => o == rp a .E ++ rp (o.length - a) .C) = true := by decide +kernel

theorem ck4 : ck A4 (fun w o => A4.contains w && zeroed o) = true := by decide +kernel

theorem c1 : closedC A1 .C 54 4 4 = true := by decide +kernel
theorem c1' : closedC A1 .C 1 0 4 = true := by decide +kernel
theorem c2 : closedC A2 .C 54 1 4 = true := by decide +kernel
theorem c2' : closedC A2 .C 1 0 4 = true := by decide +kernel
theorem c3 : closedC A3 .C 54 4 4 = true := by decide +kernel
theorem c3' : closedC A3 .C 1 0 4 = true := by decide +kernel
theorem cs : closedC As .E 54 24 24 = true := by decide +kernel
theorem cs' : closedC As .E 1 0 4 = true := by decide +kernel
theorem c4 : closedC A4 .C 54 144 144 = true := by decide +kernel
theorem c4' : closedC A4 .C 1 0 4 = true := by decide +kernel

/-! ## A width on a word -/

theorem drive {T : List (List Bool)} {t : St} {lo hi c g n : Nat} {w w1 : List Bool} {o : List St} (h : closedC T t 54 lo hi = true)
    (h1 : closedC T t 1 0 c = true) (hr : wrun (rp g .E ++ rp 18 .C) w = some (w1, o)) (hw : w1 ∈ T) (hn : 18 ≤ n) :
    ∃ w2 j, w2 ∈ T ∧ (n - 18) / 54 * lo ≤ j ∧ j ≤ (n - 18) / 54 * hi + 54 * c ∧
      ∀ X Y, ZAns (o ++ rp j t) X Y → ZAns (rp g .E ++ rp n .C) (app w X) (app w2 Y) := by
  obtain ⟨w2, j, a1, a2, a3, a4⟩ := closedC_run h h1 (n - 18) hw
  refine ⟨w2, j, a1, a2, a3, fun X Y hz => ?_⟩
  obtain ⟨Z, z1, z2⟩ := zans_append _ hz
  have e : rp n St.C = rp 18 .C ++ rp (n - 18) .C := by rw [← rp_add, Nat.add_sub_cancel' hn]
  rw [e, ← List.append_assoc]
  exact zans_concat (wrun_ok hr z1) (a4 _ _ z2)

theorem z8_app {m : Nat} (hm : 8 ≤ m) (X : Tape) : zblk m 0 X = dt z8 (zblk (m - 8) 0 X) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 8 + r := ⟨m - 8, by omega⟩
  rw [zblk_ext r 8 0 X (by decide), Nat.add_sub_cancel_left]
  rfl

/-- The last block, showing 0, gets the visits `o` and many looks. -/
theorem zeroed_ok {o : List St} (h : zeroed o = true) : ∃ i, i ≤ 80 ∧ ∀ (j m : Nat) (X Y : Tape), 20 ≤ j → 8 ≤ m →
    ZAns (rp (i + (j - 20)) .C) X Y → ZAns (o ++ rp j .C) (zblk m 0 X) (zblk m 0 Y) := by
  unfold zeroed at h
  split at h
  · rename_i ds o' hr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h2⟩, h3⟩ := h
    refine ⟨o'.length, h3, fun j m X Y hj hm hz => ?_⟩
    rw [rp_add] at hz
    obtain ⟨Z, z1, z2⟩ := zans_append _ hz
    have e : rp j St.C = rp 20 .C ++ rp (j - 20) .C := by rw [← rp_add, Nat.add_sub_cancel' hj]
    rw [e, ← List.append_assoc]
    refine zans_concat (Y := zblk m 0 Z) ?_ (zpass_all m _ z2)
    rw [z8_app hm, z8_app hm]
    exact runB_ok hr (by rw [h2]; exact zans_zt (zpass_all _ _ z1) (CE_C _))
  · cases h

theorem eight_ok {o : List St} (h : eight o = true) : ∃ i, i ≤ 80 ∧ ∀ m, 8 ≤ m →
    ZAns o (zblk m 0 blank) (zblk (m + i) 8 blank) := by
  unfold eight at h
  split at h
  · rename_i ds o' hr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h2⟩, h3⟩ := h
    refine ⟨o'.length, h3, fun m hm => ?_⟩
    have e : zblk (m + o'.length) 8 blank = dt (.z2 :: .z2 :: List.replicate 6 .z0) (zblk (m - 8 + o'.length) 0 blank) := by
      rw [(by omega : m + o'.length = 8 + (m - 8 + o'.length)), zblk_ext _ 8 8 blank (by decide)]
      rfl
    have z := zans_zt (growN (m - 8) o'.length) (CE_C _)
    rw [← h2] at z
    rw [e, z8_app hm]
    exact runB_ok hr z
  · cases h

theorem blank_C (q : Nat) : ZAns (rp q .C) blank (zblk q 0 blank) := by
  have := growN 0 q; rwa [Nat.zero_add] at this

theorem zblk_join (m q : Nat) : zblk m 0 (zblk q 0 blank) = zblk (m + q) 0 blank := (zblk_ext q m 0 blank (pow3_pos m)).symm

theorem count_low {m v n : Nat} (h : v + n < 3 ^ m) (X : Tape) : ZAns (rp n .E) (zblk m v X) (zblk m (v + n) X) := by
  have := count_run (n := n) (by omega : v < 3 ^ m) (X := X) (Y := X) (by rw [Nat.div_eq_of_lt h]; exact .nil _)
  rwa [Nat.mod_eq_of_lt h] at this

/-! ## The last pieces of the tape -/

def End (X : Tape) : Prop := X = blank ∨ ∃ v m, v < 3 ^ 4 ∧ X = us 1 (zblk 4 v (us 1 (zblk m 0 blank)))

/-- Visits in `E` at the end of the tape write a word `011`, and digits behind it. -/
theorem blank_E {q : Nat} (hq : 1 ≤ q) : ZAns (rp q .E) blank (us 1 (zblk (q - 1) 0 blank)) := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have := growN 0 q
  rw [Nat.zero_add] at this
  exact .cons e_blank (ua (CE_E q) (dbl_E q) this)

theorem end_step {v m : Nat} (hv : v < 3 ^ 4) (q : Nat) :
    ∃ Y, End Y ∧ ZAns (rp q .C) (us 1 (zblk 4 v (us 1 (zblk m 0 blank)))) Y :=
  ⟨_, .inr ⟨(v + 2 * q) % 3 ^ 4, m + (v + 2 * q) / 3 ^ 4, Nat.mod_lt _ (by decide), rfl⟩,
    ua (CE_C q) (dbl_C q) (count_run hv (ua (CE_E _) (dbl_E _) (growN m _)))⟩

/-- The glider and many looks at the end of the tape. -/
theorem end_new {q : Nat} (hq : 41 ≤ q) : ∃ Y, End Y ∧ ZAns (rp 5 .E ++ rp q .C) blank Y := by
  refine ⟨_, .inr ⟨2 * q % 3 ^ 4, 2 * q / 3 ^ 4 - 1, Nat.mod_lt _ (by decide), rfl⟩,
    zans_concat (blank_E (by decide)) (ua (CE_C q) (dbl_C q) ?_)⟩
  have h1 : 1 ≤ (0 + 2 * q) / 3 ^ 4 := div_ge (by decide) (by omega)
  have := count_run (n := 2 * q) (pow3_pos 4) (blank_E h1)
  rwa [Nat.zero_add] at this

/-! ## The forms, and one width -/

/-- What can stand behind the long block in a width of size `N`; the last block has at least `B` digits while it can come to show a
long number. -/
def Behind (B N : Nat) (R : Tape) : Prop :=
  (∃ m v m', m ≤ 3 ∧ v < 3 ^ m ∧ 6 ≤ m' ∧ R = tail m v m') ∨
  (∃ w m', w ∈ A2 ++ A3 ∧ B ≤ m' ∧ m' ≤ 2 * N ∧ R = app w (zblk m' 0 blank)) ∨
  (∃ w m' z, w ∈ As ∧ B ≤ m' ∧ m' ≤ 2 * N ∧ z ≤ 3 * N ∧ R = app w (zblk m' z blank)) ∨
  (∃ w m' X, w ∈ A4 ∧ 8 ≤ m' ∧ End X ∧ R = app w (zblk m' 0 X))

theorem A1_tail {w : List Bool} (h : w ∈ A1) (m : Nat) : ∃ v, v < 3 ^ 3 ∧ app w (zblk m 0 blank) = tail 3 v (m + 1) := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  refine ⟨v, List.mem_range.mp hv, ?_⟩
  rw [← app_app, ← app_app, ← app_app, zw_app]
  rfl

theorem step_Z {B N g n : Nat} (hN : 1000 ≤ N) (hB : 8 ≤ B) (hB' : 8 * N ≤ 3 ^ (B - 4)) (hg : g = 0 ∨ g = 5) (hn : 2 * N ≤ n)
    (hn' : n ≤ 5 * N) {w : List Bool} {m : Nat} (hw : w ∈ A2 ++ A3) (h1 : B ≤ m) (h2 : m ≤ 2 * N) :
    ∃ R', Behind B (2 * N) R' ∧ ZAns (rp g .E ++ rp n .C) (app w (zblk m 0 blank)) R' := by
  obtain ⟨w1, o, hr, hp⟩ := ck_ok ck2 hw hg
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hp
  rcases hp with ⟨hw1, ho⟩ | ⟨hw1, ho⟩ | ⟨hw1, ho⟩ | ⟨hw1, ho⟩
  · obtain ⟨i, hi, hz⟩ := zeroed_ok ho
    obtain ⟨w2, j, a1, a2, a3, a4⟩ := drive (n := n) c1 c1' hr hw1 (by omega)
    obtain ⟨v, hv, e⟩ := A1_tail a1 (m + (i + (j - 20)))
    have h := a4 _ _ (hz j m _ _ (by omega) (by omega) (blank_C _))
    rw [zblk_join, e] at h
    exact ⟨_, .inl ⟨3, v, m + (i + (j - 20)) + 1, by decide, hv, by omega, rfl⟩, h⟩
  · obtain ⟨i, hi, hz⟩ := zeroed_ok ho
    obtain ⟨w2, j, a1, a2, a3, a4⟩ := drive (n := n) c2 c2' hr hw1 (by omega)
    have h := a4 _ _ (hz j m _ _ (by omega) (by omega) (blank_C _))
    rw [zblk_join] at h
    exact ⟨_, .inr (.inl ⟨w2, _, List.mem_append_left _ a1, by omega, by omega, rfl⟩), h⟩
  · obtain ⟨i, hi, hz⟩ := zeroed_ok ho
    obtain ⟨w2, j, a1, a2, a3, a4⟩ := drive (n := n) c3 c3' hr hw1 (by omega)
    have h := a4 _ _ (hz j m _ _ (by omega) (by omega) (blank_C _))
    rw [zblk_join] at h
    exact ⟨_, .inr (.inl ⟨w2, _, List.mem_append_right _ a1, by omega, by omega, rfl⟩), h⟩
  · obtain ⟨i, hi, hz⟩ := eight_ok ho
    obtain ⟨w2, j, a1, a2, a3, a4⟩ := drive (n := n) cs cs' hr hw1 (by omega)
    have hp : 3 ^ (B - 4) ≤ 3 ^ (m + i) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨_, .inr (.inr (.inl ⟨w2, m + i, 8 + j, a1, by omega, by omega, by omega, rfl⟩)),
      a4 _ _ (zans_concat (hz m (by omega)) (count_low (by omega) _))⟩

theorem step_S {B N g n : Nat} (hN : 1000 ≤ N) (hB : 8 ≤ B) (hB' : 8 * N ≤ 3 ^ (B - 4)) (hg : g = 0 ∨ g = 5) (hn : 2 * N ≤ n)
    (hn' : n ≤ 5 * N) {w : List Bool} {m z : Nat} (hw : w ∈ As) (h1 : B ≤ m) (h2 : m ≤ 2 * N) (h3 : z ≤ 3 * N) :
    ∃ R', Behind B (2 * N) R' ∧ ZAns (rp g .E ++ rp n .C) (app w (zblk m z blank)) R' := by
  obtain ⟨w1, o, hr, hp⟩ := ck_ok ck3 hw hg
  have hp4 : 3 ^ (B - 4) ≤ 3 ^ (m - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpm : 3 ^ (m - 4) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at hp
  rcases hp with ⟨hw1, ho, hl⟩ | ⟨hw1, a, ha, ho⟩
  · obtain ⟨w2, j, a1, a2, a3, a4⟩ := drive (n := n) cs cs' hr hw1 (by omega)
    refine ⟨_, .inr (.inr (.inl ⟨w2, m, z + (o.length + j), a1, by omega, by omega, by omega, rfl⟩)), a4 _ _ ?_⟩
    rw [ho, ← rp_add, List.length_replicate]
    exact count_low (by omega) _
  · obtain ⟨w2, j, a1, a2, a3, a4⟩ := drive (n := n) c4 c4' hr hw1 (by omega)
    generalize o.length - a = b at ho
    obtain ⟨c, e, hc, he, hwp⟩ := wipes_low 0 (m - 4) (z + a) (by omega)
    rw [(by omega : m - 4 + (0 + 4) = m)] at hc hwp
    have hrun : ∀ Y, ZAns (rp e .E ++ rp (b + j - c) .C) blank Y → ZAns (o ++ rp j .C) (zblk m z blank) (zblk m 0 Y) := by
      intro Y hY
      rw [ho, List.append_assoc, ← rp_add]
      exact zans_concat (count_low (by omega) _) (wipes_run hwp (by omega) hY)
    rcases he with rfl | rfl
    · exact ⟨_, .inr (.inr (.inr ⟨w2, m + (b + j - c), blank, a1, by omega, .inl rfl, rfl⟩)),
        a4 _ _ (by rw [← zblk_join]; exact hrun _ (blank_C _))⟩
    · obtain ⟨Y, hY, hz⟩ := end_new (q := b + j - c) (by omega)
      exact ⟨_, .inr (.inr (.inr ⟨w2, m, Y, a1, by omega, hY, rfl⟩)), a4 _ _ (hrun _ hz)⟩

theorem step_4 {g n : Nat} (hg : g = 0 ∨ g = 5) (hn : 100 ≤ n) {w : List Bool} {m : Nat} {X : Tape} (hw : w ∈ A4) (hm : 8 ≤ m)
    (hX : End X) : ∃ w' m' X', w' ∈ A4 ∧ 8 ≤ m' ∧ End X' ∧
      ZAns (rp g .E ++ rp n .C) (app w (zblk m 0 X)) (app w' (zblk m' 0 X')) := by
  obtain ⟨w1, o, hr, hp⟩ := ck_ok ck4 hw hg
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hp
  obtain ⟨i, hi, hz⟩ := zeroed_ok hp.2
  obtain ⟨w2, j, a1, a2, a3, a4⟩ := drive (n := n) c4 c4' hr hp.1 (by omega)
  rcases hX with rfl | ⟨v, m2, hv, rfl⟩
  · exact ⟨w2, m + (i + (j - 20)), blank, a1, by omega, .inl rfl,
      a4 _ _ (by rw [← zblk_join]; exact hz j m _ _ (by omega) hm (blank_C _))⟩
  · obtain ⟨Y, hY, h⟩ := end_step (m := m2) hv (i + (j - 20))
    exact ⟨w2, m, Y, a1, hm, hY, a4 _ _ (hz j m _ _ (by omega) hm h)⟩

/-- **The list is closed**: whatever stands behind the long block gets through a width, and is of these forms again. -/
theorem behind_step {B N g n : Nat} (hN : 1000 ≤ N) (hB : 8 ≤ B) (hB' : 8 * N ≤ 3 ^ (B - 4)) (hg : g = 0 ∨ g = 5) (hn : 2 * N ≤ n)
    (hn' : n ≤ 5 * N) {R : Tape} (h : Behind B N R) :
    ∃ R', Behind B (2 * N) R' ∧ ZAns (rp g .E ++ rp n .C) R R' := by
  rcases h with ⟨m, v, m', h1, h2, h3, rfl⟩ | ⟨w, m, hw, h1, h2, rfl⟩ | ⟨w, m, z, hw, h1, h2, h3, rfl⟩ | ⟨w, m, X, hw, h1, h2, rfl⟩
  · obtain ⟨m1, v1, m1', a1, a2, a3, h⟩ := tail_ok 0 hg (by omega : 250 ≤ n) h1 h2 h3
    exact ⟨_, .inl ⟨m1, v1, m1', a1, a2, a3, rfl⟩, by rwa [rp_zero, List.nil_append] at h⟩
  · exact step_Z hN hB hB' hg hn hn' hw h1 h2
  · exact step_S hN hB hB' hg hn hn' hw h1 h2 h3
  · obtain ⟨w', m', X', a1, a2, a3, h⟩ := step_4 hg (by omega : 100 ≤ n) hw h1 h2
    exact ⟨_, .inr (.inr (.inr ⟨w', m', X', a1, a2, a3, rfl⟩)), h⟩

/-! ## A width with two long blocks -/

/-- The first long block, showing any `w`, gets `E^a C^b E^c`. -/
theorem first {M w a b c : Nat} (hw : w < 3 ^ M) (ha : a < 3 ^ M) (hb : 2 * M ≤ b) : ∃ e b', e ≤ 4 * M + 1 ∧ b - 2 * M ≤ b' ∧ b' ≤ b ∧
    ∀ X Y, ZAns (rp e .E ++ rp b' .C ++ rp (c / 3 ^ M) .E) X Y →
      ZAns (rp a .E ++ rp b .C ++ rp c .E) (zblk M w X) (zblk M (c % 3 ^ M) Y) := by
  have hp := pow3_pos M
  obtain ⟨c1, e, h1, h2, h3⟩ := wipes_ex M ((w + a) % 3 ^ M) (Nat.mod_lt _ hp)
  have hq : (w + a) / 3 ^ M < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  refine ⟨(w + a) / 3 ^ M + e, b - c1, by omega, by omega, by omega, fun X Y h => ?_⟩
  obtain ⟨Z2, h12, h5⟩ := zans_append _ h
  rw [rp_add, List.append_assoc] at h12
  obtain ⟨Z1, h4, h6⟩ := zans_append _ h12
  have h7 := count_run (n := c) hp (X := Z2) (Y := Y) (by rw [Nat.zero_add]; exact h5)
  rw [Nat.zero_add] at h7
  exact zans_concat (zans_concat (count_run hw h4) (wipes_run h3 (by omega) h6)) h7

/-- The second one, showing `z` below its top digits. -/
theorem second {D z a b c B N : Nat} (hD : 4 ≤ D) (hz : z + a ≤ 3 ^ (D - 4)) (hc : c ≤ 3 ^ (D - 4)) (hN : 1000 ≤ N) (hB : 8 ≤ B)
    (hB' : 8 * N ≤ 3 ^ (B - 4)) (hb : 4 * N + 2 * D ≤ b) (hb' : b ≤ 5 * N) {T : Tape} (hT : Behind B N T) :
    ∃ T', Behind B (2 * N) T' ∧ ZAns (rp a .E ++ rp b .C ++ rp c .E) (zblk D z T) (zblk D c T') := by
  obtain ⟨c1, e, h1, he, h3⟩ := wipes_low 0 (D - 4) (z + a) (by omega)
  rw [(by omega : D - 4 + (0 + 4) = D)] at h1 h3
  obtain ⟨T', hT', h⟩ := behind_step (n := b - c1) hN hB hB' he (by omega) (by omega) hT
  have h4 := count_low (n := c) (v := 0) (by rw [Nat.zero_add]; exact low_lt hD hc) T'
  rw [Nat.zero_add] at h4
  exact ⟨T', hT', zans_concat (zans_concat (count_low (low_lt hD hz) _) (wipes_run h3 (by omega) h)) h4⟩

/-- The tape of the third machine after its first long block has filled: `(011)^6`, that block, of `M` digits, showing any `w`,
`(011)^6`, a second long block, of `D` digits, and what stands behind it. -/
def Form4 (M D B k : Nat) (R : Tape) : Prop := ∃ w z T, w < 3 ^ M ∧ z * 3 ^ M ≤ 4 * 2 ^ k ∧ Behind B (2 ^ k) T ∧
  R = us 6 (zblk M w (us 6 (zblk D z T)))

theorem W_len : ∀ u, u < 27 → (W u).length ≤ 8 := by decide

/-- The sizes in a width: `P = 3^M`, `Q = 3^(D-4)`, `N = 2^k`, and `E^e C^b E^q` is what the first block passes on. -/
theorem arith4 {M D N P Q z e b b0 q f l c : Nat} (hP : 0 < P) (hN : 100 * M + 10 * D + 10000 ≤ N) (hf : 16 * N ≤ P * Q)
    (hQ : 100 * M + 100 ≤ Q) (hz : z * P ≤ 4 * N) (he : e ≤ 4 * M + 1) (hfl : f ≤ 8) (hl : l ≤ 8) (h0 : b0 = 2 * N / 27 - f + l)
    (hb : 8 * b0 - 2 * M ≤ b) (hb' : b ≤ 8 * b0) (hc : c ≤ N) (hq : q * P ≤ c) :
    z + 8 * e ≤ Q ∧ 8 * q ≤ Q ∧ 4 * N + 2 * D ≤ 8 * b ∧ 8 * b ≤ 5 * N ∧ 8 * q * P ≤ 4 * (2 * N) := by
  have hz2 : 4 * z ≤ Q := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm P (4 * z), Nat.mul_assoc]; omega) hP
  have hq2 : 8 * q ≤ Q := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm P (8 * q), Nat.mul_assoc]; omega) hP
  exact ⟨by omega, hq2, by omega, by omega, by rw [Nat.mul_assoc]; omega⟩

theorem step4 {M D B k : Nat} (hM : 5 ≤ M) (hD : 4 ≤ D) (hB : 8 ≤ B) (hN : 100 * M + 10 * D + 10000 ≤ 2 ^ k)
    (hQ : 100 * M + 100 ≤ 3 ^ (D - 4)) (hf : 16 * 2 ^ k ≤ 3 ^ M * 3 ^ (D - 4)) (hB' : 8 * 2 ^ k ≤ 3 ^ (B - 4)) {R : Tape}
    (h : Form4 M D B k R) : ∃ R', Form4 M D B (k + 1) R' ∧ ZAns (sched3 (2 ^ k)) R R' := by
  obtain ⟨w, z, T, hw, hz, hT, rfl⟩ := h
  have hvst : vst (2 ^ k) < 81 := Nat.mod_lt _ (by decide)
  have ha := W3_len _ hvst
  have hbE : bE (2 ^ k) ≤ 4 * 2 ^ k := by unfold bE; omega
  have hc : 8 * (bE (2 ^ k) / 81) ≤ 2 ^ k := by omega
  have hP := pow3_pos M
  have h40 : 3 ^ 5 ≤ 3 ^ M := Nat.pow_le_pow_right (by decide) hM
  have hu : 2 * 2 ^ k % 27 < 27 := Nat.mod_lt _ (by decide)
  have hWl := W_len _ hu
  have hf3 := f3_le _ hvst
  have hW : W3 (vst (2 ^ k)) = rp (W3 (vst (2 ^ k))).length .E := List.eq_replicate_of_mem (W3_E _ hvst)
  unfold sched3
  generalize (W3 (vst (2 ^ k))).length = l at ha hW
  generalize hb0 : 2 * 2 ^ k / 27 - f3 (vst (2 ^ k)) + (W (2 * 2 ^ k % 27)).length = b0
  generalize bE (2 ^ k) / 81 = c at hc
  obtain ⟨e, b, h1, h2, h3, h4⟩ := first (a := 8 * l) (b := 8 * b0) (c := 8 * c) hw (by omega) (by omega)
  obtain ⟨s1, s2, s3, s4, s5⟩ := arith4 hP hN hf hQ hz h1 hf3 hWl hb0.symm h2 h3 hc (Nat.div_mul_le_self (8 * c) (3 ^ M))
  obtain ⟨T', hT', h5⟩ := second hD s1 s2 (by omega) hB hB' s3 s4 hT
  refine ⟨_, ⟨8 * c % 3 ^ M, 8 * (8 * c / 3 ^ M), T', Nat.mod_lt _ hP, ?_, ?_, rfl⟩, us_word 6 _ ?_ ?_⟩
  · rw [Nat.pow_succ, Nat.mul_comm (2 ^ k)]; exact s5
  · rw [Nat.pow_succ, Nat.mul_comm (2 ^ k)]; exact hT'
  · rw [hW]; exact CE_append (CE_append (CE_E _) (CE_C _)) (CE_E _)
  · rw [hW, dbls6]
    exact h4 _ _ (us_word 6 _ (CE_append (CE_append (CE_E _) (CE_C _)) (CE_E _)) (by rw [dbls6]; exact h5))

theorem climb4 {M D B k W : Nat} (hM : 5 ≤ M) (hD : 4 ≤ D) (hB : 8 ≤ B) (hN : 100 * M + 10 * D + 10000 ≤ 2 ^ k)
    (hQ : 100 * M + 100 ≤ 3 ^ (D - 4)) (hf : 2 ^ (W + 3) ≤ 3 ^ M * 3 ^ (D - 4)) (hB' : 2 ^ (W + 2) ≤ 3 ^ (B - 4)) (hk : 7 ≤ k)
    {R : Tape} (h : Form4 M D B k R) (j : Nat) (hj : k + j ≤ W) :
    ∃ R', Form4 M D B (k + j) R' ∧ Reach k (front3 k R) (k + j) (front3 (k + j) R') := by
  induction j with
  | zero => exact ⟨R, h, .refl _ _⟩
  | succ j ih =>
    obtain ⟨R1, h1, r1⟩ := ih (by omega)
    have p0 : 2 ^ k ≤ 2 ^ (k + j) := Nat.pow_le_pow_right (by decide) (by omega)
    have p1 : 2 ^ (k + j + 4) ≤ 2 ^ (W + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have p2 : 2 ^ (k + j + 3) ≤ 2 ^ (W + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add 2 (k + j) 4] at p1
    rw [Nat.pow_add 2 (k + j) 3] at p2
    obtain ⟨R2, h2, z⟩ := step4 (k := k + j) hM hD hB (by omega) hQ (by omega) (by omega) h1
    exact ⟨R2, h2, r1.trans (reach3 (by omega) z)⟩

/-- **From any such tape `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` runs until its second long block fills**: from width `k` to every
width `W` with `2^(W+3) ≤ 3^M · 3^(D-4)` and `2^(W+2) ≤ 3^(B-4)` it does not halt, and it comes to `W` with the tape still of this form. -/
theorem second_block_reaches {M D B k W : Nat} (hM : 5 ≤ M) (hD : 4 ≤ D) (hB : 8 ≤ B) (hk : 7 ≤ k) (hW : k ≤ W)
    (hN : 100 * M + 10 * D + 10000 ≤ 2 ^ k) (hQ : 100 * M + 100 ≤ 3 ^ (D - 4)) (hf : 2 ^ (W + 3) ≤ 3 ^ M * 3 ^ (D - 4))
    (hB' : 2 ^ (W + 2) ≤ 3 ^ (B - 4)) {R : Tape} (h : Form4 M D B k R) :
    ∃ n R', 2 ^ W ≤ n + 2 ^ k ∧ Form4 M D B W R' ∧
      steps n ⟨counter k 0, front3 k R, .A⟩ = some ⟨counter W 0, front3 W R', .A⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j, W = k + j := ⟨W - k, by omega⟩
  obtain ⟨R', h1, n, hn, h2⟩ := climb4 hM hD hB hN hQ hf hB' hk h j (Nat.le_refl _)
  exact ⟨n, R', hn, h1, h2⟩

theorem second_block_runs {M D B k W : Nat} (hM : 5 ≤ M) (hD : 4 ≤ D) (hB : 8 ≤ B) (hk : 7 ≤ k) (hW : k ≤ W)
    (hN : 100 * M + 10 * D + 10000 ≤ 2 ^ k) (hQ : 100 * M + 100 ≤ 3 ^ (D - 4)) (hf : 2 ^ (W + 3) ≤ 3 ^ M * 3 ^ (D - 4))
    (hB' : 2 ^ (W + 2) ≤ 3 ^ (B - 4)) {R : Tape} (h : Form4 M D B k R) (t : Nat) (ht : t + 2 ^ k ≤ 2 ^ W) :
    steps t ⟨counter k 0, front3 k R, .A⟩ ≠ none := by
  obtain ⟨n, R', hn, _, h1⟩ := second_block_reaches hM hD hB hk hW hN hQ hf hB' h
  intro h0
  obtain ⟨b, rfl⟩ : ∃ b, n = t + b := ⟨n - t, by omega⟩
  obtain ⟨e, he⟩ := steps_le trans h1
  cases h0.symm.trans he

end Trio
