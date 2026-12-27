import Rebuild

/-!
# The end of a build phase, for every size

A build phase ends at `w^k 4 w^i 0 0 1^N 0`, or the same with `4 4`, where `i` is 0, 1 or 2 (`k` stands for `1^k 0`).
The `N` ones are then rebuilt in place, with the words `w^k` still on their left.  With `N = 6(u+1) + r` there are 36 cases:

* in 13 of them (`direct`) the head is back at the left end after one sweep, and the ones stand there as pieces `x`;
* in the other 23 (`ends`) the opening is followed by the rounds of `Rebuild.lean`, and one of two closings (`last`),
  by the number of pieces left over.

The tables were found by `py/ends.py`.  Lean checks every row for all sizes with the runner of `SymRun.lean`.
-/

namespace H39050

open TM SymRun

/-- A closing: from `w^(n+need)` to `w^(k+a) J w^(n+out) 0 0 1^be`, in `moves` moves of the runner. -/
structure Last where
  need : Nat
  a : Nat
  J : List Nat
  out : Nat
  be : Nat
  moves : Nat × Nat

/-- A case with rounds: from `w^(k+a) sep` in front of `6(u+1) + r` ones to `pre w^(k+b) junk x^(u+cut)`.
`moves` and `movesB` are the runner's moves in front of words and in front of a barrier. -/
structure End where
  sep : List Nat
  r : Nat
  a : Nat
  pre : List Nat
  b : Nat
  junk : List Nat
  cut : Nat
  last0 : Last
  last1 : Last
  moves : Nat × Nat
  movesB : Nat × Nat

def End.last (e : End) : Nat → Last
  | 0 => e.last0
  | _ => e.last1

/-- A case that ends after one sweep: from `w^(k+a) sep` to `w^(k+b) J x^(u+cut)`. -/
structure Direct where
  sep : List Nat
  r : Nat
  a : Nat
  b : Nat
  J : List Nat
  cut : Nat
  moves : Nat × Nat

def ends : List End := [
  ⟨[4], 2, 4, [12, 4, 5], 3, [5, 6], 2,
    ⟨2, 2, [0, 0, 15], 2, 10, (242, 22)⟩, ⟨2, 2, [0, 0, 15, 0, 0, 10], 1, 10, (246, 22)⟩, (185, 29), (379, 32)⟩,
  ⟨[4], 3, 4, [12, 4, 5], 2, [4, 6, 8], 2,
    ⟨6, 4, [0, 0, 10], 2, 30, (407, 5)⟩, ⟨11, 3, [0, 0, 5], 6, 55, (825, 26)⟩, (230, 29), (421, 32)⟩,
  ⟨[4], 5, 4, [12, 4, 5], 3, [8, 6], 2,
    ⟨9, 2, [4, 0, 0, 5, 0, 0, 5], 4, 45, (676, 26)⟩, ⟨5, 3, [0, 0, 5, 6, 10], 2, 25, (388, 31)⟩, (187, 29), (378, 32)⟩,
  ⟨[4, 6], 0, 3, [12, 5], 3, [8, 6], 2,
    ⟨6, 1, [4, 6, 11], 3, 30, (451, 25)⟩, ⟨5, 3, [4, 0, 0, 5, 0, 0, 5], 2, 25, (329, 32)⟩, (225, 29), (419, 32)⟩,
  ⟨[4, 6], 3, 2, [12, 5], 2, [5, 6], 3,
    ⟨2, 1, [0, 0, 10], 2, 10, (198, 17)⟩, ⟨2, 1, [0, 0, 10, 0, 0, 10], 1, 10, (202, 17)⟩, (216, 29), (407, 32)⟩,
  ⟨[4, 6], 4, 3, [12, 5], 2, [4, 6, 8], 3,
    ⟨6, 4, [0, 0, 5], 2, 30, (358, 32)⟩, ⟨8, 1, [4, 4, 0, 0, 5], 5, 40, (575, 25)⟩, (253, 29), (443, 32)⟩,
  ⟨[4, 6, 6], 1, 1, [13], 2, [8, 6], 3,
    ⟨3, 1, [4, 0, 0, 5], 2, 15, (204, 25)⟩, ⟨2, 1, [4, 6, 11], 1, 10, (161, 25)⟩, (274, 29), (465, 32)⟩,
  ⟨[4, 6, 6], 4, 1, [13], 2, [5, 6], 4,
    ⟨2, 1, [0, 0, 5], 2, 10, (144, 17)⟩, ⟨2, 1, [0, 0, 5, 0, 0, 10], 1, 10, (148, 17)⟩, (274, 29), (464, 32)⟩,
  ⟨[4, 6, 6], 5, 1, [13], 1, [4, 6, 8], 4,
    ⟨3, 1, [4, 4, 0, 0, 5], 1, 15, (189, 25)⟩, ⟨2, 1, [4, 0, 0, 8, 5], 1, 10, (142, 25)⟩, (308, 29), (496, 32)⟩,
  ⟨[4, 4], 0, 3, [12, 4, 5], 2, [7, 6, 6], 1,
    ⟨1, 2, [0, 0, 15], 2, 5, (197, 22)⟩, ⟨2, 2, [0, 0, 15, 6, 0, 0, 5], 1, 10, (239, 22)⟩, (173, 29), (375, 32)⟩,
  ⟨[4, 4], 2, 3, [12, 4, 5], 3, [3, 6], 2,
    ⟨1, 2, [0, 0, 18], 1, 5, (196, 22)⟩, ⟨2, 2, [0, 0, 18, 0, 0, 5], 1, 10, (241, 22)⟩, (182, 29), (376, 32)⟩,
  ⟨[4, 4], 3, 1, [12, 5], 2, [9], 2,
    ⟨1, 1, [0, 0, 13, 5], 0, 5, (162, 17)⟩, ⟨5, 2, [0, 0, 5], 3, 25, (317, 22)⟩, (213, 29), (404, 32)⟩,
  ⟨[4, 4], 4, 3, [12, 4, 5], 2, [7, 6, 4], 2,
    ⟨1, 2, [0, 0, 15, 6, 4], 0, 5, (214, 22)⟩, ⟨3, 2, [0, 0, 15, 0, 0, 5], 2, 15, (283, 22)⟩, (192, 29), (384, 32)⟩,
  ⟨[4, 4], 5, 1, [12, 4, 5], 3, [], 2,
    ⟨3, 0, [], 5, 15, (239, 5)⟩, ⟨2, 2, [0, 0, 15], 1, 10, (233, 22)⟩, (182, 29), (373, 32)⟩,
  ⟨[4, 4, 6], 0, 1, [12, 5], 4, [], 2,
    ⟨2, 0, [], 5, 10, (161, 32)⟩, ⟨2, 3, [0, 0, 10], 1, 10, (168, 32)⟩, (220, 29), (414, 32)⟩,
  ⟨[4, 4, 6], 1, 1, [12, 5], 1, [7, 6, 6], 2,
    ⟨1, 1, [0, 0, 10], 2, 5, (153, 17)⟩, ⟨2, 1, [0, 0, 10, 6, 0, 0, 5], 1, 10, (195, 17)⟩, (226, 29), (417, 32)⟩,
  ⟨[4, 4, 6], 3, 1, [12, 5], 2, [3, 6], 3,
    ⟨1, 1, [0, 0, 13], 1, 5, (152, 17)⟩, ⟨2, 1, [0, 0, 13, 0, 0, 5], 1, 10, (197, 17)⟩, (219, 29), (410, 32)⟩,
  ⟨[4, 4, 6], 4, 1, [13], 3, [9], 3,
    ⟨1, 2, [0, 0, 8, 5], 0, 5, (92, 13)⟩, ⟨2, 3, [4, 5], 1, 10, (124, 13)⟩, (260, 29), (450, 32)⟩,
  ⟨[4, 4, 6], 5, 1, [12, 5], 1, [7, 6, 4], 3,
    ⟨1, 1, [0, 0, 10, 6, 4], 0, 5, (170, 17)⟩, ⟨3, 1, [0, 0, 10, 0, 0, 5], 2, 15, (239, 17)⟩, (232, 29), (420, 32)⟩,
  ⟨[4, 4, 6, 6], 0, 1, [13], 2, [7, 6, 4], 3,
    ⟨1, 2, [0, 0, 5, 6, 4], 0, 5, (100, 13)⟩, ⟨3, 2, [0, 0, 5, 0, 0, 5], 2, 15, (169, 13)⟩, (283, 29), (477, 32)⟩,
  ⟨[4, 4, 6, 6], 1, 1, [13], 5, [], 3,
    ⟨1, 0, [], 5, 5, (79, 13)⟩, ⟨2, 4, [0, 0, 5], 1, 10, (125, 13)⟩, (281, 29), (472, 32)⟩,
  ⟨[4, 4, 6, 6], 2, 1, [13], 2, [7, 6, 6], 3,
    ⟨1, 2, [0, 0, 5], 2, 5, (83, 13)⟩, ⟨2, 2, [0, 0, 5, 6, 0, 0, 5], 1, 10, (125, 13)⟩, (282, 29), (473, 32)⟩,
  ⟨[4, 4, 6, 6], 4, 1, [13], 3, [3, 6], 4,
    ⟨1, 2, [0, 0, 8], 1, 5, (82, 13)⟩, ⟨2, 2, [0, 0, 8, 0, 0, 5], 1, 10, (127, 13)⟩, (279, 29), (469, 32)⟩]

def direct : List Direct := [
  ⟨[4], 0, 3, 2, [0, 0, 15, 6], 1, (303, 22)⟩,
  ⟨[4], 1, 3, 2, [0, 0, 15, 0, 0], 2, (307, 22)⟩,
  ⟨[4], 4, 3, 2, [0, 0, 15, 4], 2, (317, 22)⟩,
  ⟨[4, 6], 1, 2, 2, [0, 0, 10, 6], 2, (289, 22)⟩,
  ⟨[4, 6], 2, 2, 2, [0, 0, 10, 0, 0], 3, (288, 22)⟩,
  ⟨[4, 6], 5, 2, 2, [0, 0, 10, 4], 3, (295, 22)⟩,
  ⟨[4, 6, 6], 0, 1, 2, [0, 0, 5, 4], 3, (287, 22)⟩,
  ⟨[4, 6, 6], 2, 1, 2, [0, 0, 5, 6], 3, (284, 22)⟩,
  ⟨[4, 6, 6], 3, 1, 2, [0, 0, 5, 0, 0], 4, (282, 22)⟩,
  ⟨[4, 4], 1, 3, 2, [0, 0, 15, 0, 0, 10], 1, (317, 22)⟩,
  ⟨[4, 4, 6], 2, 2, 2, [0, 0, 10, 0, 0, 10], 2, (300, 22)⟩,
  ⟨[4, 4, 6, 6], 3, 1, 2, [0, 0, 5, 0, 0, 10], 3, (296, 22)⟩,
  ⟨[4, 4, 6, 6], 5, 1, 3, [9], 4, (281, 32)⟩]

/-! ## The runs -/

/-- `w^(k+a) sep 0 0 1^(6(u+1)+r) 0` after the prefix `P`, as the runner reads it. -/
def before (a : Nat) (sep : List Nat) (r : Nat) (t : List Item) : List Item :=
  cs P ++ .r W 1 a :: (cs (word sep) ++ .c false :: .c false :: .r six 2 1 :: (cs (List.replicate r true) ++ .c false :: t))

/-- The left side while the ones are rebuilt. -/
def held (e : End) (s : List Item) : List Item :=
  cs [true, true] ++ (s ++ (cs (word e.junk).reverse ++ .r W' 1 e.b :: cs (word e.pre).reverse))

def zeros (n : Nat) : List Item := cs (List.replicate n false)

abbrev X := word [5]

abbrev CK := check (δ := trans)

set_option maxRecDepth 100000 in
/-- Openings in front of words. -/
theorem open_run : ∀ e ∈ ends, CK e.moves
    ⟨[] ++ zeros 30, before e.a e.sep e.r (.r W 3 2 :: cs [false, false]), .A⟩
    ⟨held e [.r W' 3 1, .r X' 2 e.cut] ++ zeros 27, .c false :: cs (List.replicate 5 true), .B⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Openings in front of a barrier `w 1^10 0`. -/
theorem openBar_run : ∀ e ∈ ends, CK e.movesB
    ⟨[] ++ zeros 30, before e.a e.sep e.r (cs (word [6, 10]) ++ .r W 3 4 :: cs [false, false]), .A⟩
    ⟨held e (cs W' ++ [.r X' 2 e.cut]) ++ zeros 27,
      cs [false, false] ++ .r W 3 2 :: (cs [false, false] ++ cs (List.replicate 20 true)), .B⟩ = true := by
  decide +kernel

/-- Closings, with `i` pieces `x` left over. -/
def closed (e : End) (i : Nat) : Bool :=
  CK (e.last i).moves ⟨held e [.r W' 2 (e.last i).need, .r X' 0 i] ++ zeros 30, [.c false], .B⟩
    ⟨[] ++ zeros 25, cs P ++ (.r W 1 (e.last i).a :: (cs (word (e.last i).J) ++ .r W 2 (e.last i).out ::
      (cs [false, false] ++ cs (List.replicate (e.last i).be true)))), .A⟩

set_option maxRecDepth 100000 in
theorem close0_run : ∀ e ∈ ends, closed e 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem closeOne_run : ∀ e ∈ ends, closed e 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem direct_run : ∀ e ∈ direct, CK e.moves
    ⟨[] ++ zeros 30, before e.a e.sep e.r (.r W 3 2 :: cs [false, false]), .A⟩
    ⟨[] ++ zeros 22, cs P ++ (.r W 1 e.b :: (cs (word e.J) ++ .r X 2 e.cut :: .r W 3 1 ::
      (cs [false, false] ++ cs (List.replicate 5 true)))), .A⟩ = true := by
  decide +kernel

/-! ## The theorems -/

theorem before_den (x y p a r : Nat) (sep : List Nat) (T : Tape) (t : List Item) :
    den x y p T (before a sep r t) = app P (rep (x + a) W (app (word sep) (cons false (cons false
      (rep (6 * (y + 1) + r) [true] (cons false (den x y p T t))))))) := by
  unfold before
  rw [den_cs]
  show app P (rep (x + a) W (den x y p T (cs (word sep) ++ _))) = _
  rw [den_cs]
  show app P (rep (x + a) W (app (word sep) (cons false (cons false
    (rep (y + 1) six (den x y p T (cs (List.replicate r true) ++ .c false :: t))))))) = _
  rw [den_cs, six_ones, ones, ← rep_add]; rfl

/-- What stays at the left end during the rounds. -/
def End.left (e : End) (k : Nat) : Tape :=
  app (word e.junk).reverse (rep (k + e.b) W' (app (word e.pre).reverse blank))

theorem held_den (x y p : Nat) (e : End) (s : List Item) :
    den x y p blank (held e s) = app [true, true] (den x y p (e.left x) s) := by
  unfold held
  have h := den_cs x y p blank (word e.pre).reverse []
  rw [List.append_nil] at h
  rw [den_cs, den_app, den_cs]
  show app [true, true] (den x y p (app (word e.junk).reverse (rep (x + e.b) W' (den x y p blank _))) s) = _
  rw [h]; rfl

theorem cs_ones (x y p n : Nat) (T : Tape) : den x y p T (cs (List.replicate n true)) = rep n [true] T := by
  have h := den_cs x y p T (List.replicate n true) []
  rw [List.append_nil, ones] at h; exact h

/-- From the end of the opening to the left end: `c + 1` words are there, `i + 2j` pieces, and `i < 2` of them stay over. -/
theorem last_part {e : End} (he : e ∈ ends) {i : Nat} (hi : i < 2) (j n c k : Nat) (T : Tape)
    (hn : c + 1 + j = n + (e.last i).need) :
    Goes (midL (e.left k) (i + 2 * j) (c + 1) T)
      (canon (rep (k + (e.last i).a) W (app (word (e.last i).J) (rep (n + (e.last i).out) W
        (cons false (cons false (rep ((e.last i).be + 5 * j) [true] T))))))) := by
  have a := rounds (e.left k) i j c T
  have hc : closed e i = true := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with h | h <;> subst h
    · exact close0_run e he
    · exact closeOne_run e he
  have b := rule hc k n 0 (rep (5 * j) [true] T)
  rw [held_den, den_cs] at b
  simp only [SymRun.den, den_cs, cs_ones] at b
  simp only [var, Nat.zero_add] at b
  rw [← rep_add] at b
  rw [hn] at a
  exact .trans a b

/-- **The end of a build phase** with rounds: `N = 6(u+1) + r` ones between the words `w^(k+a) sep` and a level of `c+2`
words.  The pieces `u + cut = i + 2j` give `j` words and `5j` ones. -/
theorem build_end {e : End} (he : e ∈ ends) {i : Nat} (hi : i < 2) (u j n c k : Nat) (T : Tape)
    (hu : u + e.cut = i + 2 * j) (hn : c + 1 + j = n + (e.last i).need) :
    Goes (canon (rep (k + e.a) W (app (word e.sep) (cons false (cons false (rep (6 * (u + 1) + e.r) [true]
        (cons false (rep (c + 2) W (cons false (cons false T))))))))))
      (canon (rep (k + (e.last i).a) W (app (word (e.last i).J) (rep (n + (e.last i).out) W
        (cons false (cons false (rep ((e.last i).be + 5 * j + 5) [true] T))))))) := by
  have a := rule (l := []) (open_run e he) k u c T
  rw [before_den, held_den] at a
  have b := last_part he hi j n c k (rep 5 [true] T) hn
  rw [← hu, ← rep_add] at b
  exact .trans a b

/-- **The end of a build phase in front of a barrier** `w 1^10 0`: a new level is made of the `N` ones. -/
theorem build_end_barrier {e : End} (he : e ∈ ends) {i : Nat} (hi : i < 2) (u j n c k : Nat) (T : Tape)
    (hu : u + e.cut = i + 2 * j) (hn : 1 + j = n + (e.last i).need) :
    Goes (canon (rep (k + e.a) W (app (word e.sep) (cons false (cons false (rep (6 * (u + 1) + e.r) [true]
        (cons false (app (word [6, 10]) (rep (c + 4) W (cons false (cons false T)))))))))))
      (canon (rep (k + (e.last i).a) W (app (word (e.last i).J) (rep (n + (e.last i).out) W
        (cons false (cons false (rep ((e.last i).be + 5 * j) [true]
          (cons false (rep (c + 2) W (cons false (cons false (rep 20 [true] T))))))))))) ) := by
  have a := rule (l := []) (openBar_run e he) k u c T
  rw [before_den, held_den, den_cs] at a
  have b := last_part he hi j n 0 k (cons false (rep (c + 2) W (cons false (cons false (rep 20 [true] T)))))
    (by omega)
  rw [← hu] at b
  exact .trans a b

/-- **The end of a build phase in one sweep**: the ones become pieces `x` that stay where they are. -/
theorem build_end_direct {e : Direct} (he : e ∈ direct) (u c k : Nat) (T : Tape) :
    Goes (canon (rep (k + e.a) W (app (word e.sep) (cons false (cons false (rep (6 * (u + 1) + e.r) [true]
        (cons false (rep (c + 2) W (cons false (cons false T))))))))))
      (canon (rep (k + e.b) W (app (word e.J) (rep (u + e.cut) X (rep (c + 1) W
        (cons false (cons false (rep 5 [true] T)))))))) := by
  have a := rule (l := []) (l' := []) (direct_run e he) k u c T
  rw [before_den, den_cs] at a
  simp only [SymRun.den, den_cs, cs_ones] at a
  exact a

/-- The table is complete: each separator, each `i = 0, 1, 2` and each `r < 6` has a case. -/
theorem all_cases : ∀ s ∈ [[4], [4, 4]], ∀ i < 3, ∀ r < 6,
    (∃ e ∈ ends, e.sep = s ++ List.replicate i 6 ∧ e.r = r) ∨ (∃ e ∈ direct, e.sep = s ++ List.replicate i 6 ∧ e.r = r) := by
  decide

end H39050
