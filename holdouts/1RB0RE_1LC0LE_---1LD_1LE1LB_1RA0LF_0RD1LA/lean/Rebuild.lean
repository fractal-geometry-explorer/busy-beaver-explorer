import Machine
import SymRun

/-!
# The parts of a rebuild, for every size

`w = 1111110`, `x = 111110`.  A block of `B` ones that has reached the left end is rebuilt into words `w`:

* `openW`, `openB`: `B = 6(u+1) + r` ones are cut into pieces `x` (in front of words `w`, or of a barrier `w 1^10 0`);
* `round1`: two pieces `x` become one word `w` and five 1s of the next run;
* `close1`: what is left at the left end is worked off, until the head stands in A at the left end again with the usual
  prefix `0 1 0 0 w 11110 x`.  What is left depends on `s = B mod 12` (the tables `J`, `K`, `Out`, `Be`).

`small`: the last words of the first block, and the step that turns the run behind it into the block at the left end.
Each part is one evaluation of the checked runner of `SymRun.lean`.
-/

namespace H39050

open TM SymRun

/-- `k` stands for `1^k 0`. -/
def word (s : List Nat) : List Bool := s.flatMap fun k => List.replicate k true ++ [false]

abbrev W := word [6]
/-- `w` and `x` read from the right. -/
abbrev W' := W.reverse
abbrev X' := (word [5]).reverse
abbrev six := List.replicate 6 true

/-- The prefix at the left end between rebuilds, and while a block of 1s stands behind it. -/
abbrev P := word [0, 1, 0, 6, 4, 5]
abbrev P1 := word [0, 1, 0, 6, 5, 4]

abbrev Goes : Config → Config → Prop := SymRun.Reach trans

/-- The head in A at the left end, the tape `P X`. -/
def canon (X : Tape) : Config := ⟨blank, app P X, .A⟩

/-- The head in A at the left end, the tape `P1 1^B X`. -/
def block (B : Nat) (X : Tape) : Config := ⟨blank, app P1 (rep B [true] X), .A⟩

/-- What is left at the left end after the opening, by `r = B mod 6`. -/
def Z : Nat → List Nat
  | 0 => [13, 6, 4, 6] | 1 => [13, 7, 11] | 2 => [12, 5, 2, 6] | 3 => [12, 6, 9] | 4 => [13, 6, 4, 4] | _ => [12, 5, 5, 6]

/-- Inside a rebuild: `L x^m w^k 11 B> 0 T`, and the same with the word `Z_r` at the left end. -/
def midL (L : Tape) (m k : Nat) (T : Tape) : Config := ⟨app [true, true] (rep k W' (rep m X' L)), cons false T, .B⟩
def mid (r : Nat) : Nat → Nat → Tape → Config := midL (app (word (Z r)).reverse blank)

/-- `B = 6(u+1) + r` ones are cut into `u + cut r` pieces. -/
def cut : Nat → Nat
  | 0 => 0 | 1 => 0 | _ => 1

/-- By `s = B mod 12`: the junk in front, the words needed, the words out, and the 1s added. -/
def J : Nat → List Nat
  | 0 => [6, 4, 0, 0, 5] | 1 => [0, 0, 5, 6, 5] | 2 => [6, 4] | 3 => [0, 0, 5] | 4 => [6, 4, 4] | 5 => []
  | 6 => [6, 4] | 7 => [0, 0, 10, 0, 0, 5] | 8 => [4, 8, 5, 5] | 9 => [0, 0, 10] | 10 => [0, 0, 5] | _ => [0, 0, 20]
def K : Nat → Nat
  | 0 => 2 | 1 => 2 | 2 => 8 | 3 => 10 | 4 => 1 | 5 => 4 | 6 => 1 | 7 => 6 | 8 => 3 | 9 => 5 | 10 => 4 | _ => 2
def Out : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 0 | 5 => 4 | 6 => 1 | 7 => 2 | 8 => 1 | 9 => 3 | 10 => 3 | _ => 1
def Be : Nat → Nat
  | 0 => 10 | 1 => 10 | 2 => 40 | 3 => 50 | 4 => 5 | 5 => 20 | 6 => 5 | 7 => 30 | 8 => 15 | 9 => 25 | 10 => 20 | _ => 10
/-- The pieces `x` left over. -/
def odd : Nat → Nat
  | 0 => 1 | 1 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0

/-! ## The runs -/

/-- `B = 6(u+1) + r` ones after `P1`, as the runner reads them. -/
def start (r : Nat) (t : List Item) : List Item :=
  cs P1 ++ .r six 1 1 :: (cs (List.replicate r true) ++ .c false :: t)

/-- The left side inside a rebuild. -/
def inside (r : Nat) (s : List Item) : List Item := cs [true, true] ++ (s ++ cs (word (Z r)).reverse)

def nOpen : Nat → Nat × Nat
  | 0 => (144, 29)
  | 1 => (155, 29)
  | 2 => (141, 29)
  | 3 => (143, 29)
  | 4 => (162, 29)
  | _ => (152, 29)

theorem openW_run : ∀ r < 6, check (δ := trans) (nOpen r)
    ⟨[] ++ cs (List.replicate 30 false), start r (.r W 2 2 :: cs [false, false]), .A⟩
    ⟨inside r [.r W' 2 1, .r X' 1 (cut r)] ++ cs (List.replicate 27 false), .c false :: cs (List.replicate 5 true), .B⟩ = true := by
  decide +kernel

def nBarrier : Nat → Nat × Nat
  | 0 => (375, 32)
  | 1 => (382, 32)
  | 2 => (349, 32)
  | 3 => (351, 32)
  | 4 => (365, 32)
  | _ => (356, 32)

set_option maxRecDepth 100000 in
theorem openB_run : ∀ r < 6, check (δ := trans) (nBarrier r)
    ⟨[] ++ cs (List.replicate 30 false), start r (cs (word [6, 10]) ++ .r W 2 4 :: cs [false, false]), .A⟩
    ⟨inside r (cs W' ++ [.r X' 1 (cut r)]) ++ cs (List.replicate 27 false),
      cs [false, false] ++ .r W 2 2 :: (cs [false, false] ++ cs (List.replicate 20 true)), .B⟩ = true := by
  decide +kernel

theorem round_run : check (δ := trans) (49, 29)
    ⟨cs [true, true] ++ [.r W' 1 1, .r X' 0 2], [.c false], .B⟩
    ⟨cs [true, true] ++ [.r W' 1 2], .c false :: cs (List.replicate 5 true), .B⟩ = true := by
  decide +kernel

/-- The runner's moves and the blank cells left over. -/
def nClose : Nat → (Nat × Nat) × Nat
  | 0 => ((102, 7), 25)
  | 1 => ((101, 22), 25)
  | 2 => ((432, 32), 7)
  | 3 => ((560, 11), 9)
  | 4 => ((82, 23), 25)
  | 5 => ((199, 10), 21)
  | 6 => ((62, 11), 25)
  | 7 => ((299, 29), 20)
  | 8 => ((168, 13), 17)
  | 9 => ((246, 28), 21)
  | 10 => ((190, 3), 25)
  | _ => ((116, 32), 21)

set_option maxRecDepth 100000 in
theorem close_run : ∀ s < 12, check (δ := trans) (nClose s).1
    ⟨inside (s % 6) [.r W' 1 (K s), .r X' 0 (odd s)] ++ cs (List.replicate 30 false), [.c false], .B⟩
    ⟨[] ++ cs (List.replicate (nClose s).2 false),
      cs P ++ (cs (word (J s)) ++ .r W 1 (Out s) :: (cs [false, false] ++ cs (List.replicate (Be s) true))), .A⟩ = true := by
  decide +kernel

theorem small_run :
    (check (δ := trans) (6, 18) ⟨[] ++ cs (List.replicate 30 false), cs P ++ cs [false, false], .A⟩
      ⟨[] ++ cs (List.replicate 26 false), cs P1 ++ cs six, .A⟩ &&
    check (δ := trans) (14, 8) ⟨[] ++ cs (List.replicate 30 false), cs P ++ .r W 0 1 :: cs [false, false], .A⟩
      ⟨[] ++ cs (List.replicate 22 false), cs P ++ (cs [false, false] ++ cs (List.replicate 15 true)), .A⟩ &&
    check (δ := trans) (181, 17) ⟨[] ++ cs (List.replicate 30 false), cs P ++ .r W 1 2 :: cs [false, false], .A⟩
      ⟨[] ++ cs (List.replicate 22 false), cs P ++ .r W 1 1 :: (cs [false, false] ++ cs (List.replicate 15 true)), .A⟩)
      = true := by
  decide +kernel

/-! ## The parts as theorems -/

theorem ones_add (a b : Nat) (T : Tape) : app (List.replicate a true) (rep b [true] T) = rep (a + b) [true] T := by
  rw [rep_add]
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (cons true) ih

theorem ones (a : Nat) (T : Tape) : app (List.replicate a true) T = rep a [true] T := ones_add a 0 T

theorem six_ones (n : Nat) (T : Tape) : rep n six T = rep (6 * n) [true] T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep_succ, ih, ones_add]; congr 1; omega

theorem start_den (u y p r : Nat) (T : Tape) (t : List Item) :
    den u y p T (start r t) = app P1 (rep (6 * (u + 1) + r) [true] (cons false (den u y p T t))) := by
  unfold start
  rw [den_cs]
  show app P1 (rep (u + 1) six (den u y p T (cs (List.replicate r true) ++ .c false :: t))) = _
  rw [den_cs, six_ones, ones, ← rep_add]; rfl

theorem inside_den (x y p r : Nat) (s : List Item) :
    den x y p blank (inside r s) = app [true, true] (den x y p (app (word (Z r)).reverse blank) s) := by
  unfold inside
  have e := den_cs x y p blank (word (Z r)).reverse []
  rw [List.append_nil] at e
  rw [den_cs, den_app, e]; rfl

/-- Opening in front of words. -/
theorem openW {r : Nat} (hr : r < 6) (u c : Nat) (T : Tape) :
    Goes (block (6 * (u + 1) + r) (cons false (rep (c + 2) W (cons false (cons false T)))))
      (mid r (u + cut r) (c + 1) (rep 5 [true] T)) := by
  have h := rule (l := []) (openW_run r hr) u c 0 T
  rw [start_den, inside_den] at h
  exact h

/-- Opening in front of a barrier `w 1^10 0`: a new level begins. -/
theorem openB {r : Nat} (hr : r < 6) (u c : Nat) (T : Tape) :
    Goes (block (6 * (u + 1) + r) (cons false (app (word [6, 10]) (rep (c + 4) W (cons false (cons false T))))))
      (mid r (u + cut r) 1 (cons false (rep (c + 2) W (cons false (cons false (rep 20 [true] T)))))) := by
  have h := rule (l := []) (openB_run r hr) u c 0 T
  rw [start_den, inside_den, den_cs] at h
  exact h

/-- One round: `x x` becomes `w`, and five 1s go to the next run. -/
theorem round1 (L : Tape) (m k : Nat) (T : Tape) :
    Goes (midL L (m + 2) (k + 1) T) (midL L m (k + 2) (rep 5 [true] T)) :=
  check_sound round_run k 0 0 (rep m X' L) T

theorem rounds (L : Tape) (m : Nat) : ∀ (j k : Nat) (T : Tape),
    Goes (midL L (m + 2 * j) (k + 1) T) (midL L m (k + 1 + j) (rep (5 * j) [true] T))
  | 0, _, _ => .refl _
  | j + 1, k, T => by
    have h := rounds L m j (k + 1) (rep 5 [true] T)
    rw [← rep_add, show k + 1 + 1 + j = k + 1 + (j + 1) by omega] at h
    exact .trans (round1 L (m + 2 * j) k T) h

/-- What is left is worked off until the head is back at the left end in front of the prefix `P`. -/
theorem close1 {s : Nat} (hs : s < 12) (k : Nat) (T : Tape) :
    Goes (mid (s % 6) (odd s) (k + K s) T)
      (canon (app (word (J s)) (rep (k + Out s) W (cons false (cons false (rep (Be s) [true] T)))))) := by
  have h := rule (close_run s hs) k 0 0 T
  rw [inside_den, den_cs, den_cs] at h
  simp only [SymRun.den] at h
  rw [den_cs, ← List.append_nil (cs (List.replicate (Be s) true)), den_cs, ones] at h
  simp only [var, Nat.zero_add] at h
  exact h

/-- The last words of the first block are turned into 1s, and the block of 1s behind them comes to the left end. -/
theorem drain_all : ∀ (a : Nat) (T : Tape),
    Goes (canon (rep a W (cons false (cons false T)))) (block (15 * a + 6) T)
  | 0, T => by
    have h := small_run
    simp only [Bool.and_eq_true] at h
    exact rule (l := []) (l' := []) h.1.1 0 0 0 T
  | 1, T => by
    have h := small_run
    simp only [Bool.and_eq_true] at h
    refine .trans (rule (l := []) (l' := []) h.1.2 0 0 0 T) ?_
    have k := drain_all 0 (rep 15 [true] T)
    unfold block at k ⊢; rw [← rep_add] at k; exact k
  | a + 2, T => by
    have h := small_run
    simp only [Bool.and_eq_true] at h
    refine .trans (rule (l := []) (l' := []) h.2 a 0 0 T) ?_
    have k := drain_all (a + 1) (rep 15 [true] T)
    unfold block at k ⊢
    rw [← rep_add, show 15 * (a + 1) + 6 + 15 = 15 * (a + 2) + 6 by omega] at k; exact k

/-! ## The whole rebuild -/

/-- By `s = B mod 12`: the words lost, the 1s gained, and how many words there must be. -/
def lose : Nat → Nat
  | 0 => 3 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 1 | 6 => 1 | 7 => 5 | 8 => 3 | 9 => 3 | 10 => 2 | _ => 2
def gain : Nat → Nat
  | 0 => 10 | 1 => 10 | 2 => 45 | 3 => 55 | 4 => 10 | 5 => 25 | 6 => 10 | 7 => 35 | 8 => 20 | 9 => 30 | 10 => 25 | _ => 15
def need : Nat → Nat
  | 0 => 4 | 1 => 4 | 2 => 9 | 3 => 11 | 4 => 2 | 5 => 5 | 6 => 2 | 7 => 7 | 8 => 4 | 9 => 6 | 10 => 5 | _ => 3

/-- From the opening to the end, for `B = 12q + s`: `c` words are there after the opening. -/
theorem finish {s : Nat} (hs : s < 12) (q c : Nat) (hq : 1 ≤ q) (hc : need s ≤ c + 2 + q) (T : Tape) :
    ∃ u, 6 * (u + 1) + s % 6 = 12 * q + s ∧
      Goes (mid (s % 6) (u + cut (s % 6)) (c + 1) T)
        (canon (app (word (J s)) (rep (c + 2 + q - lose s) W
          (cons false (cons false (rep (5 * q + gain s - 5) [true] T)))))) := by
  have key : ∀ u j k, 6 * (u + 1) + s % 6 = 12 * q + s → u + cut (s % 6) = odd s + 2 * j → c + 1 + j = k + K s →
      k + Out s = c + 2 + q - lose s → Be s + 5 * j = 5 * q + gain s - 5 →
      ∃ u, 6 * (u + 1) + s % 6 = 12 * q + s ∧
      Goes (mid (s % 6) (u + cut (s % 6)) (c + 1) T)
        (canon (app (word (J s)) (rep (c + 2 + q - lose s) W
          (cons false (cons false (rep (5 * q + gain s - 5) [true] T)))))) := fun u j k h1 h2 h3 h4 h5 =>
    (⟨u, h1, by
      have a := rounds (app (word (Z (s % 6))).reverse blank) (odd s) j c T
      have b := close1 hs k (rep (5 * j) [true] T)
      rw [← rep_add, h4, h5] at b
      rw [h2]; rw [h3] at a; exact .trans a b⟩)
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [cut, odd, K, Out, Be, lose, gain, need, Nat.reduceMod] at key hc ⊢
  · exact key (2 * q - 1) (q - 1) (c + q - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q - 1) (q - 1) (c + q - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q - 1) q (c + q - 7) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q - 1) q (c + q - 9) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q - 1) q (c + q) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q - 1) q (c + q - 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q) q (c + q) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q) q (c + q - 5) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q) q (c + q - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q) q (c + q - 4) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q) q (c + q - 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact key (2 * q) q (c + q - 1) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **The rebuild** of a first level `w^a 0 0 1^b 0` in front of a level `w^c 0 0 T`: with `15a + b + 6 = 12q + s`,
`s < 12`, the two become one level with junk `J s` in front. -/
theorem rebuild {a b q s c : Nat} (hs : s < 12) (hB : 15 * a + b + 6 = 12 * q + s) (hq : 1 ≤ q) (hc : 2 ≤ c)
    (hn : need s ≤ c + q) (T : Tape) :
    Goes (canon (rep a W (cons false (cons false (rep b [true] (cons false (rep c W (cons false (cons false T)))))))))
      (canon (app (word (J s)) (rep (c + q - lose s) W (cons false (cons false (rep (5 * q + gain s) [true] T)))))) := by
  obtain ⟨u, hu, h⟩ := finish hs q (c - 2) hq (by omega) (rep 5 [true] T)
  have g := openW (r := s % 6) (by omega) u (c - 2) T
  have d := drain_all a (rep b [true] (cons false (rep c W (cons false (cons false T)))))
  have e : gain s = gain s - 5 + 5 := by
    have : ∀ s < 12, gain s = gain s - 5 + 5 := by decide
    exact this s hs
  unfold block at d g
  rw [← rep_add, show 15 * a + 6 + b = 12 * q + s by omega] at d
  rw [hu, show c - 2 + 2 = c by omega] at g
  rw [← rep_add, show c - 2 + 2 + q = c + q by omega, show 5 * q + gain s - 5 + 5 = 5 * q + gain s by omega] at h
  exact d.trans (g.trans h)

/-- **The rebuild in front of a barrier** `w 1^10 0`: a new level is made, and the level behind the barrier loses two
words and gains twenty 1s. -/
theorem rebuild_barrier {a b q s c : Nat} (hs : s < 12) (hB : 15 * a + b + 6 = 12 * q + s) (hq : 1 ≤ q) (hc : 4 ≤ c)
    (hn : need s ≤ q + 2) (T : Tape) :
    Goes (canon (rep a W (cons false (cons false (rep b [true] (cons false (app (word [6, 10])
        (rep c W (cons false (cons false T))))))))))
      (canon (app (word (J s)) (rep (q + 2 - lose s) W (cons false (cons false (rep (5 * q + gain s - 5) [true]
        (cons false (rep (c - 2) W (cons false (cons false (rep 20 [true] T)))))))))) ) := by
  obtain ⟨u, hu, h⟩ := finish hs q 0 hq (by omega)
    (cons false (rep (c - 2) W (cons false (cons false (rep 20 [true] T)))))
  have g := openB (r := s % 6) (by omega) u (c - 4) T
  have d := drain_all a (rep b [true] (cons false (app (word [6, 10]) (rep c W (cons false (cons false T))))))
  unfold block at d g
  rw [← rep_add, show 15 * a + 6 + b = 12 * q + s by omega] at d
  rw [hu, show c - 4 + 4 = c by omega, show c - 4 + 2 = c - 2 by omega] at g
  rw [show 0 + 2 + q = q + 2 by omega] at h
  exact d.trans (g.trans h)

end H39050
