import Machine

/-! # 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC can only halt on untouched tape

Written by `py/untouched.py`.  `MCfg` is the machine with a third cell value, `none` = never visited, which reads as 0;
every step writes `some _`.  `halt_untouched`: if the run from blank tape halts, then at the halt the cell under the
head and every cell to its right have never been visited.  So a halt needs the head to come back to the right end of
the visited tape.

The proof is a finite invariant: the state, the cell under the head and the 4 cells on each side are always one of
the listed situations, and farther out a visited 0 is always followed by a visited 1 (going away from the head) and an
untouched cell only by untouched cells. -/

namespace H1125

open TM

abbrev MTape := Nat → Option Bool

structure MCfg where
  l : MTape
  r : MTape
  st : St

def mcons (a : Bool) (s : MTape) : MTape
  | 0 => some a
  | n + 1 => s n

def pcons (a : Option Bool) (s : MTape) : MTape
  | 0 => a
  | n + 1 => s n

def rd (a : Option Bool) : Bool := a.getD false

/-- One step on marked tape. -/
def mstep (c : MCfg) : Option MCfg :=
  match trans c.st (rd (c.r 0)) with
  | none => none
  | some (w, .R, s) => some ⟨mcons w c.l, fun n => c.r (n + 1), s⟩
  | some (w, .L, s) => some ⟨fun n => c.l (n + 1), pcons (c.l 0) (mcons w fun n => c.r (n + 1)), s⟩

/-- Forget the marks. -/
def forget (c : MCfg) : Config := ⟨fun n => rd (c.l n), fun n => rd (c.r n), c.st⟩

theorem forget_step (c : MCfg) : step (forget c) = (mstep c).map forget := by
  obtain ⟨l, r, q⟩ := c
  simp only [step, TM.step, mstep, forget]
  rcases h : trans q (rd (r 0)) with _ | ⟨w, d, s⟩
  · rfl
  · cases d
    · simp only [Option.map, forget, Option.some.injEq, TM.Cfg.mk.injEq, and_true]
      refine ⟨rfl, ?_⟩
      funext n; rcases n with _ | _ | n <;> rfl
    · simp only [Option.map, forget, Option.some.injEq, TM.Cfg.mk.injEq, and_true]
      refine ⟨?_, rfl⟩
      funext n; rcases n with _ | n <;> rfl

def msteps : Nat → MCfg → Option MCfg
  | 0, c => some c
  | n + 1, c => (mstep c).bind (msteps n)

theorem forget_steps (n : Nat) (c : MCfg) : steps n (forget c) = (msteps n c).map forget := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h := forget_step c
    cases hm : mstep c with
    | none => simp [steps, TM.steps, msteps, hm] at h ⊢; simp [step] at h; simp [h]
    | some d =>
      rw [hm] at h
      show TM.steps trans (n + 1) (forget c) = _
      rw [TM.steps_succ_of_step trans n h]
      simpa [msteps, hm] using ih d

/-- Blank tape, nothing visited. -/
def minit : MCfg := ⟨fun _ => none, fun _ => none, .A⟩

/-! ## The invariant -/

def num : Option Bool → Nat
  | some false => 0
  | some true => 1
  | none => 2

def qn : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- Which cell may follow which, going away from the head. -/
def okp (a b : Nat) : Bool := match a with
  | 0 => b == 1
  | 1 => true
  | _ => b == 2

/-- The number of a situation, in base 3. -/
def key (q l0 l1 l2 l3 r0 r1 r2 r3 r4 : Nat) : Nat :=
  ((((((((q * 3 + l0) * 3 + l1) * 3 + l2) * 3 + l3) * 3 + r0) * 3 + r1) * 3 + r2) * 3 + r3) * 3 + r4

/-- The situations. -/
def keys : List Nat := [
  847, 849, 850, 851, 854, 1090, 1092, 1093, 1094, 1097, 1333, 1335, 1336, 1337, 1340, 2520, 2521, 2528, 2548, 
  2550, 2551, 2552, 2555, 3006, 3007, 3014, 3034, 3036, 3037, 3038, 3041, 3249, 3250, 3257, 3277, 3279, 3280, 
  3281, 3284, 3492, 3493, 3500, 3520, 3522, 3523, 3524, 3527, 4221, 4222, 4229, 4249, 4251, 4252, 4253, 4256, 
  6436, 6438, 6439, 6440, 6443, 7299, 7300, 7301, 7327, 7380, 7381, 7382, 7408, 7542, 7543, 7544, 7570, 7623, 
  7624, 7625, 7651, 7785, 7786, 7787, 7813, 7866, 7867, 7868, 7894, 9000, 9001, 9002, 9028, 9081, 9082, 9083, 
  9084, 9085, 9086, 9089, 9109, 9486, 9487, 9488, 9514, 9567, 9568, 9569, 9570, 9571, 9572, 9575, 9595, 9729, 
  9730, 9731, 9757, 9810, 9811, 9812, 9813, 9814, 9815, 9818, 9838, 9972, 9973, 9974, 10000, 10053, 10054, 10055, 
  10056, 10057, 10058, 10061, 10081, 10701, 10702, 10703, 10729, 10782, 10783, 10784, 10785, 10786, 10787, 10790, 
  10810, 12888, 12889, 12890, 12916, 12969, 12970, 12971, 12997, 19530, 19531, 19538, 19558, 19611, 19612, 19639, 
  19682, 27003, 27004, 27005, 27010, 27012, 27013, 27014, 27017, 27026, 27064, 27066, 27067, 27068, 27071, 27084, 
  27085, 27086, 27091, 27093, 27094, 27095, 27098, 27107, 27134, 27215, 28702, 28704, 28705, 28706, 28709, 28785, 
  28786, 28787, 29188, 29190, 29191, 29192, 29195, 29197, 29199, 29200, 29201, 29204, 29213, 29251, 29253, 29254, 
  29255, 29258, 29271, 29272, 29273, 29278, 29280, 29281, 29282, 29285, 29294, 29321, 29402, 29413, 29415, 29416, 
  29417, 29420, 29431, 29433, 29434, 29435, 29438, 29440, 29442, 29443, 29444, 29447, 29456, 29483, 29494, 29496, 
  29497, 29498, 29501, 29514, 29515, 29516, 29521, 29523, 29524, 29525, 29528, 29537, 29564, 29645, 29656, 29658, 
  29659, 29660, 29663, 29674, 29676, 29677, 29678, 29681, 29683, 29685, 29686, 29687, 29690, 29699, 29757, 29758, 
  29759, 30403, 30405, 30406, 30407, 30410, 30486, 30487, 30488, 32590, 32592, 32593, 32594, 32673, 32674, 32675, 
  32804, 40105, 40107, 40108, 40109, 40112, 40348, 40350, 40351, 40352, 40355, 40591, 40593, 40594, 40595, 40598, 
  41563, 41565, 41566, 41567, 41570, 41583, 41584, 41585, 41590, 41592, 41593, 41594, 41597, 41606, 41795, 41806, 
  41808, 41809, 41810, 41813, 41826, 41827, 41828, 41833, 41835, 41836, 41837, 41840, 41849, 41876, 41887, 41889, 
  41890, 41891, 41894, 41907, 41908, 41909, 41914, 41916, 41917, 41918, 41921, 41930, 41957, 42038, 42049, 42051, 
  42052, 42053, 42056, 42069, 42070, 42071, 42076, 42078, 42079, 42080, 42083, 42092, 42281, 42292, 42294, 42295, 
  42296, 42299, 42535, 42537, 42538, 42539, 42542, 42778, 42780, 42781, 42782, 42785, 43507, 43509, 43510, 43511, 
  43514, 45694, 45696, 45697, 45698, 45701, 46659, 46660, 46661, 46666, 46668, 46669, 46670, 46673, 46682, 46902, 
  46903, 46904, 46909, 46911, 46912, 46913, 46916, 46925, 47145, 47146, 47147, 47152, 47154, 47155, 47156, 47159, 
  47168, 48360, 48361, 48362, 48367, 48448, 48450, 48451, 48452, 48455, 48468, 48469, 48470, 48475, 48477, 48478, 
  48479, 48482, 48491, 48518, 48599, 48846, 48847, 48848, 48853, 48855, 48856, 48857, 48860, 48869, 48927, 48928, 
  48929, 48934, 48936, 48937, 48938, 48941, 48950, 49089, 49090, 49091, 49096, 49098, 49099, 49100, 49103, 49112, 
  49116, 49117, 49118, 49123, 49125, 49126, 49127, 49130, 49139, 49170, 49171, 49172, 49177, 49179, 49180, 49181, 
  49184, 49193, 49197, 49198, 49199, 49204, 49206, 49207, 49208, 49211, 49220, 49247, 49328, 49332, 49333, 49334, 
  49339, 49341, 49342, 49343, 49346, 49355, 49413, 49414, 49415, 49420, 49422, 49423, 49424, 49427, 49436, 50061, 
  50062, 50063, 50068, 50142, 50143, 50144, 50149, 50151, 50152, 50153, 50156, 50300, 52248, 52249, 52250, 52255, 
  58816, 61509, 61510, 61511, 61588, 61590, 61591, 61592, 61595, 61995, 61996, 61997, 62074, 62076, 62077, 62078, 
  62081, 62238, 62239, 62240, 62317, 62319, 62320, 62321, 62324, 62481, 62482, 62483, 62560, 62562, 62563, 62564, 
  62567, 63210, 63211, 63212, 63289, 63291, 63292, 63293, 63296, 65883, 65884, 65885, 65890, 65892, 65893, 65894, 
  65897, 65906, 66369, 66370, 66371, 66376, 66378, 66379, 66380, 66383, 66392, 66448, 66450, 66473, 66612, 66613, 
  66614, 66619, 66621, 66622, 66623, 66626, 66635, 66691, 66693, 66716, 66855, 66856, 66857, 66862, 66864, 66865, 
  66866, 66869, 66878, 66934, 66936, 66959, 67584, 67585, 67586, 67591, 67593, 67594, 67595, 67598, 67607, 68070, 
  68071, 68072, 68149, 68151, 68152, 68153, 68156, 68556, 68557, 68558, 68635, 68637, 68638, 68639, 68642, 68644, 
  68646, 68647, 68648, 68651, 68660, 68799, 68800, 68801, 68878, 68880, 68881, 68882, 68885, 68887, 68889, 68890, 
  68891, 68894, 68903, 69042, 69043, 69044, 69121, 69123, 69124, 69125, 69128, 69130, 69132, 69133, 69134, 69137, 
  69146, 69771, 69772, 69773, 69850, 69852, 69853, 69854, 69857, 71958, 71959, 71960, 72037, 72039, 72062, 78519, 
  78520, 78521, 78598, 78600, 78681, 79086, 79087, 79088, 79093, 79095, 79096, 79097, 79100, 79109, 79489, 79491, 
  79492, 79493, 79514, 79572, 79573, 79574, 79579, 79581, 79582, 79583, 79586, 79595, 79732, 79734, 79735, 79736, 
  79757, 79815, 79816, 79817, 79822, 79824, 79825, 79826, 79829, 79838, 79975, 79977, 79978, 79979, 80000, 80058, 
  80059, 80060, 80065, 80067, 80068, 80069, 80072, 80081, 80787, 80788, 80789, 80794, 80796, 80797, 80798, 80801, 
  80810, 81190, 81192, 81193, 81194, 81197, 81199, 81201, 81202, 81203, 81206, 81215, 81253, 81255, 81256, 81257, 
  81260, 81273, 81274, 81275, 81280, 81282, 81283, 81284, 81287, 81296, 81323, 81404, 81676, 81678, 81679, 81680, 
  81683, 81685, 81687, 81688, 81689, 81692, 81701, 81739, 81741, 81742, 81743, 81746, 81759, 81760, 81761, 81919, 
  81921, 81922, 81923, 81926, 81928, 81930, 81931, 81932, 81935, 81944, 81982, 81984, 81985, 81986, 81989, 82002, 
  82003, 82004, 82009, 82011, 82012, 82013, 82016, 82025, 82052, 82133, 82162, 82164, 82165, 82166, 82169, 82171, 
  82173, 82174, 82175, 82178, 82187, 82225, 82227, 82228, 82229, 82232, 82245, 82246, 82247, 82891, 82893, 82894, 
  82895, 82898, 82954, 82956, 82957, 82958, 82961, 82974, 82975, 82976, 85078, 85080, 85081, 85082, 85103, 85161, 
  85162, 85163, 105303, 105304, 105305, 105310, 105312, 105313, 105314, 105317, 105380, 105789, 105790, 105791, 
  105796, 105798, 105799, 105800, 105803, 105812, 105816, 105817, 105818, 105823, 105825, 105826, 105827, 105830, 
  105839, 105866, 105947, 106032, 106033, 106034, 106039, 106041, 106042, 106043, 106046, 106055, 106059, 106060, 
  106061, 106066, 106068, 106069, 106070, 106073, 106082, 106109, 106190, 106275, 106276, 106277, 106282, 106284, 
  106285, 106286, 106289, 106298, 107004, 107005, 107006, 107011, 107013, 107014, 107015, 107018, 107081]

def mask : Nat := keys.foldl (fun m k => m ||| 2 ^ k) 0

/-- The table on numbers: written cell, moves right, next state. -/
def tab (q h : Nat) : Option (Nat × Bool × Nat) := match q, h with
  | 0, 1 => some (0, true, 4)
  | 0, _ => some (1, true, 1)
  | 1, 1 => some (0, true, 4)
  | 1, _ => some (1, true, 2)
  | 2, 1 => some (1, true, 1)
  | 2, _ => some (1, false, 3)
  | 3, 1 => some (0, false, 0)
  | 3, _ => some (1, false, 0)
  | 4, 1 => some (0, false, 2)
  | 4, _ => some (1, true, 5)
  | _, 1 => some (0, true, 2)
  | _, _ => none

/-- A situation is good: it halts only on untouched tape, and all its successors are listed. -/
def good (q l0 l1 l2 l3 r0 r1 r2 r3 r4 : Nat) : Bool := match tab q r0 with
  | none => r0 == 2 && r1 == 2 && r2 == 2 && r3 == 2 && r4 == 2
  | some (w, true, p) => okp l2 l3 &&
      [0, 1, 2].all fun y => !okp r4 y || mask.testBit (key p w l0 l1 l2 r1 r2 r3 r4 y)
  | some (w, false, p) => okp r3 r4 &&
      [0, 1, 2].all fun y => !okp l3 y || mask.testBit (key p l1 l2 l3 y l0 w r1 r2 r3)

def goodKey (k : Nat) : Bool :=
  good (k / 19683) (k / 6561 % 3) (k / 2187 % 3) (k / 729 % 3) (k / 243 % 3) (k / 81 % 3) (k / 27 % 3)
    (k / 9 % 3) (k / 3 % 3) (k % 3)

set_option maxRecDepth 100000 in
theorem keys_good : keys.all goodKey = true := by decide +kernel

theorem mask_mem {k : Nat} (h : mask.testBit k = true) : k ∈ keys := by
  have aux : ∀ (L : List Nat) (m : Nat), (L.foldl (fun m k => m ||| 2 ^ k) m).testBit k = true →
      m.testBit k = true ∨ k ∈ L := by
    intro L
    induction L with
    | nil => intro m h; exact .inl h
    | cons a L ih =>
      intro m h
      rcases ih _ h with h | h
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
        rcases h with h | h
        · exact .inl h
        · have := of_decide_eq_true h
          subst this; exact .inr (.head _)
      · exact .inr (.tail _ h)
  rcases aux keys 0 h with h | h
  · simp at h
  · exact h

theorem num_lt (a : Option Bool) : num a < 3 := by rcases a with _ | _ | _ <;> decide

def keyOf (c : MCfg) : Nat :=
  key (qn c.st) (num (c.l 0)) (num (c.l 1)) (num (c.l 2)) (num (c.l 3))
    (num (c.r 0)) (num (c.r 1)) (num (c.r 2)) (num (c.r 3)) (num (c.r 4))

structure Inv (c : MCfg) : Prop where
  near : keyOf c ∈ keys
  left : ∀ i, 3 ≤ i → okp (num (c.l i)) (num (c.l (i + 1))) = true
  right : ∀ i, 4 ≤ i → okp (num (c.r i)) (num (c.r (i + 1))) = true

theorem inv_good {c : MCfg} (h : Inv c) :
    good (qn c.st) (num (c.l 0)) (num (c.l 1)) (num (c.l 2)) (num (c.l 3))
      (num (c.r 0)) (num (c.r 1)) (num (c.r 2)) (num (c.r 3)) (num (c.r 4)) = true := by
  have hk := List.all_eq_true.mp keys_good _ h.near
  have a0 := num_lt (c.l 0); have a1 := num_lt (c.l 1); have a2 := num_lt (c.l 2); have a3 := num_lt (c.l 3)
  have b0 := num_lt (c.r 0); have b1 := num_lt (c.r 1); have b2 := num_lt (c.r 2); have b3 := num_lt (c.r 3)
  have b4 := num_lt (c.r 4)
  unfold goodKey keyOf key at hk
  revert hk
  generalize num (c.l 0) = x0 at *; generalize num (c.l 1) = x1 at *; generalize num (c.l 2) = x2 at *
  generalize num (c.l 3) = x3 at *; generalize num (c.r 0) = y0 at *; generalize num (c.r 1) = y1 at *
  generalize num (c.r 2) = y2 at *; generalize num (c.r 3) = y3 at *; generalize num (c.r 4) = y4 at *
  generalize qn c.st = q
  intro hk
  generalize hK : ((((((((q * 3 + x0) * 3 + x1) * 3 + x2) * 3 + x3) * 3 + y0) * 3 + y1) * 3 + y2) * 3 + y3) * 3 + y4 = K at hk
  have e0 : K / 19683 = q := by omega
  have e1 : K / 6561 % 3 = x0 := by omega
  have e2 : K / 2187 % 3 = x1 := by omega
  have e3 : K / 729 % 3 = x2 := by omega
  have e4 : K / 243 % 3 = x3 := by omega
  have e5 : K / 81 % 3 = y0 := by omega
  have e6 : K / 27 % 3 = y1 := by omega
  have e7 : K / 9 % 3 = y2 := by omega
  have e8 : K / 3 % 3 = y3 := by omega
  have e9 : K % 3 = y4 := by omega
  rwa [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at hk

def bn (b : Bool) : Nat := if b then 1 else 0

theorem tab_trans (q : St) (a : Option Bool) :
    tab (qn q) (num a) = (trans q (rd a)).map fun t => (bn t.1, decide (t.2.1 = .R), qn t.2.2) := by
  cases q <;> rcases a with _ | _ | _ <;> rfl

theorem num_some (b : Bool) : num (some b) = bn b := by cases b <;> rfl

theorem all3 {f : Nat → Bool} (h : [0, 1, 2].all f = true) {a : Nat} (ha : a < 3) : f a = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  match a, ha with
  | 0, _ => exact h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2

theorem inv_step {c d : MCfg} (h : Inv c) (hs : mstep c = some d) : Inv d := by
  have g := inv_good h
  unfold good at g
  rw [tab_trans] at g
  unfold mstep at hs
  rcases ht : trans c.st (rd (c.r 0)) with _ | ⟨w, dir, s⟩
  · rw [ht] at hs; cases hs
  · rw [ht] at hs g
    cases dir
    · simp only [Option.some.injEq] at hs
      subst hs
      simp only [Option.map, reduceCtorEq, decide_false, Bool.and_eq_true] at g
      have m := all3 g.2 (num_lt (c.l 4))
      rw [h.left 3 (Nat.le_refl _)] at m
      refine ⟨?_, fun i hi => h.left (i + 1) (by omega), fun i hi => ?_⟩
      · have := mask_mem (by simpa using m)
        simpa [keyOf, pcons, mcons, num_some] using this
      · match i, hi with
        | 4, _ => exact g.1
        | i + 5, _ => exact h.right (i + 4) (by omega)
    · simp only [Option.some.injEq] at hs
      subst hs
      simp only [Option.map, decide_true, Bool.and_eq_true] at g
      have m := all3 g.2 (num_lt (c.r 5))
      rw [h.right 4 (Nat.le_refl _)] at m
      refine ⟨?_, fun i hi => ?_, fun i hi => h.right (i + 1) (by omega)⟩
      · have := mask_mem (by simpa using m)
        simpa [keyOf, mcons, num_some] using this
      · match i, hi with
        | 3, _ => exact g.1
        | i + 4, _ => exact h.left (i + 3) (by omega)

theorem inv_init : Inv minit := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩
  apply mask_mem
  decide +kernel

theorem inv_run {n : Nat} {c d : MCfg} (h : Inv c) (hs : msteps n c = some d) : Inv d := by
  induction n generalizing c with
  | zero => cases hs; exact h
  | succ n ih =>
    cases hm : mstep c with
    | none => simp [msteps, hm] at hs
    | some e => exact ih (inv_step h hm) (by simpa [msteps, hm] using hs)

theorem num_two {a : Option Bool} (h : num a = 2) : a = none := by
  rcases a with _ | _ | _
  · rfl
  · cases h
  · cases h

/-- If the marked run halts, the head cell and everything right of it have never been visited. -/
theorem halt_untouched {n : Nat} {d : MCfg} (hs : msteps n minit = some d) (hh : mstep d = none) :
    ∀ i, d.r i = none := by
  have h := inv_run inv_init hs
  have g := inv_good h
  unfold good at g
  rw [tab_trans] at g
  have ht : trans d.st (rd (d.r 0)) = none := by
    unfold mstep at hh
    rcases ht : trans d.st (rd (d.r 0)) with _ | ⟨w, dir, s⟩
    · rfl
    · rw [ht] at hh; cases dir <;> cases hh
  rw [ht] at g
  simp only [Option.map, Bool.and_eq_true, beq_iff_eq] at g
  have far : ∀ i, num (d.r (i + 4)) = 2 := by
    intro i
    induction i with
    | zero => exact g.2
    | succ i ih =>
      have := h.right (i + 4) (by omega)
      rw [ih] at this
      have e : i + 1 + 4 = i + 4 + 1 := by omega
      rw [e]; simpa [okp] using this
  intro i
  apply num_two
  match i with
  | 0 => exact g.1.1.1.1
  | 1 => exact g.1.1.1.2
  | 2 => exact g.1.1.2
  | 3 => exact g.1.2
  | i + 4 => exact far i

/-- The same for the machine itself: if its run from blank tape halts after `n` steps, the marked run reaches the same
configuration, and there the head cell and everything right of it are untouched. -/
theorem halt_from_blank {n : Nat} {c : Config} (hs : steps n init = some c) (hh : step c = none) :
    ∃ d, msteps n minit = some d ∧ forget d = c ∧ ∀ i, d.r i = none := by
  have e := forget_steps n minit
  have hi : forget minit = init := rfl
  rw [hi, hs] at e
  cases hm : msteps n minit with
  | none => rw [hm] at e; cases e
  | some d =>
    rw [hm] at e
    have e : c = forget d := by simpa using e
    subst e
    refine ⟨d, rfl, rfl, halt_untouched hm ?_⟩
    have := forget_step d
    rw [hh] at this
    cases hd : mstep d with
    | none => rfl
    | some x => rw [hd] at this; cases this

end H1125
