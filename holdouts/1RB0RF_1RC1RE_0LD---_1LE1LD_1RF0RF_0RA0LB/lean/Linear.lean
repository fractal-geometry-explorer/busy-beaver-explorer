import Series
import Std.Tactic.BVDecide

/-!
# The word deep in the right side, by divide and conquer

The part of the tape behind the pairs `1 0`, `1 1` starts with a single `0` and is always one of 713 short words here
(`states`).  Such a word takes `e^i a` by a short direct run of the machine (`ent`).  `leaf` follows 64 letters through
as many levels as they last; `go` doubles the number of letters: it runs the first half, brings the second half to that
depth with a few shifts (`mulp`), and runs again.
-/

namespace H143478

open TM

/-! ## Short runs inside a finite right side -/

/-- Run inside the right side until the head leaves it (`some (some _)`) or the machine halts (`some none`). -/
def ret : Nat → List Bool → List Bool → St → Option (Option (List Bool × St))
  | 0, _, _, _ => none
  | n + 1, l, r, q =>
    match trans q (r.headD false) with
    | none => some none
    | some (w, .R, q') => ret n (w :: l) r.tail q'
    | some (w, .L, q') =>
      match l with
      | [] => some (some (w :: r.tail, q'))
      | a :: l => ret n l (a :: w :: r.tail) q'

theorem ret_go (n : Nat) : ∀ l r q X q', ret n l r q = some (some (X, q')) → ∀ a L,
    Reach ⟨app l (cons a L), app r blank, q⟩ ⟨L, cons a (app X blank), q'⟩ := by
  induction n with
  | zero => intro l r q X q' h; cases h
  | succ n ih =>
    intro l r q X q' h a L
    unfold ret at h
    split at h
    · cases h
    · next w q1 e =>
      refine Reach.trans (.of 1 (c' := ⟨cons w (app l (cons a L)), app r.tail blank, q1⟩) ?_) (ih _ _ _ _ _ h a L)
      simp only [TM.steps, TM.step, app_head, app_tail, e] <;> rfl
    · next w q1 e =>
      split at h
      · cases h
        refine .of 1 ?_
        simp only [TM.steps, TM.step, app_head, app_tail, e] <;> rfl
      · next b l =>
        refine Reach.trans (.of 1 (c' := ⟨app l (cons a L), app (b :: w :: r.tail) blank, q1⟩) ?_)
          (ih _ _ _ _ _ h a L)
        simp only [TM.steps, TM.step, app_head, app_tail, e] <;> rfl

theorem ret_halt (n : Nat) : ∀ l r q, ret n l r q = some none → ∀ a L,
    HaltsC ⟨app l (cons a L), app r blank, q⟩ := by
  induction n with
  | zero => intro l r q h; cases h
  | succ n ih =>
    intro l r q h a L
    unfold ret at h
    split at h
    · next e => exact ⟨0, _, rfl, by simp only [TM.step, app_head, e]⟩
    · next w q1 e =>
      refine Reach.halts (.of 1 (c' := ⟨cons w (app l (cons a L)), app r.tail blank, q1⟩) ?_) (ih _ _ _ h a L)
      simp only [TM.steps, TM.step, app_head, app_tail, e] <;> rfl
    · next w q1 e =>
      split at h
      · cases h
      · next b l =>
        refine Reach.halts (.of 1 (c' := ⟨app l (cons a L), app (b :: w :: r.tail) blank, q1⟩) ?_) (ih _ _ _ h a L)
        simp only [TM.steps, TM.step, app_head, app_tail, e] <;> rfl

/-- Feed `e^i a` (the `e` in the two forms it takes). -/
def feed : Nat → List Bool → Option (Option (List Bool))
  | 0, X =>
    match ret 5000 [] X .A with
    | some none => some none
    | some (some (X', .D)) => some (some X')
    | _ => none
  | i + 1, X =>
    match ret 5000 [] X .F with
    | some (some (X1, .B)) =>
      match ret 5000 [] X1 .E with
      | some (some (X', .D)) => feed i X'
      | _ => none
    | some (some (X1, .E)) =>
      match ret 5000 [] X1 .F with
      | some (some (X2, .B)) =>
        match ret 5000 [] X2 .C with
        | some (some (X', .D)) => feed i X'
        | _ => none
      | _ => none
    | _ => none

theorem ret_Ret {n X q X' q'} (h : ret n [] X q = some (some (X', q'))) : Ret (app X blank) q (app X' blank) q' :=
  fun a L => ret_go n [] X q X' q' h a L

theorem feed_ok (i : Nat) : ∀ (X : List Bool) (W : Word), (∀ t, t < i → W t = false) → W i = true →
    (feed i X = some none → H (app X blank) W) ∧
    (∀ X', feed i X = some (some X') → H (app X' blank) (fun t => W (t + (i + 1))) → H (app X blank) W) := by
  induction i with
  | zero =>
    intro X W _ h1
    constructor
    · intro h
      unfold feed at h
      split at h
      · next e => exact .now (h1 ▸ .a fun a L => ret_halt _ _ _ _ e a L)
      · cases h
      · cases h
    · intro X' h h'
      unfold feed at h
      split at h
      · cases h
      · next e => cases h; exact .next (h1 ▸ .a (ret_Ret e)) h'
      · cases h
  | succ i ih =>
    intro X W h0 h1
    have key : ∀ X1, Tok false (app X blank) (app X1 blank) →
        (feed i X1 = some none → H (app X blank) W) ∧
        (∀ X', feed i X1 = some (some X') → H (app X' blank) (fun t => W (t + (i + 1 + 1))) → H (app X blank) W) := by
      intro X1 hX
      have hX : Tok (W 0) (app X blank) (app X1 blank) := by rw [h0 0 (by omega)]; exact hX
      have := ih X1 (fun t => W (t + 1)) (fun t ht => h0 _ (by omega)) h1
      exact ⟨fun h => .next hX (this.1 h), fun X' h h' => .next hX (this.2 X' h h')⟩
    unfold feed
    split
    · next e1 =>
      split
      · next e2 => exact key _ (.e1 (ret_Ret e1) (ret_Ret e2))
      · exact ⟨nofun, nofun⟩
    · next e1 =>
      split
      · next e2 =>
        split
        · next e3 => exact key _ (.e2 (ret_Ret e1) (ret_Ret e2) (ret_Ret e3))
        · exact ⟨nofun, nofun⟩
      · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩

/-! ## The table of short words -/

def cells : List Char → List Bool
  | [] => []
  | 'D' :: l => false :: cells l
  | '0' :: l => true :: false :: cells l
  | '1' :: l => true :: true :: cells l
  | _ :: l => cells l

/-- The short words, `D` for a cell `0`, `0` for `1 0`, `1` for `1 1`; `-` is blank tape. -/
def states : Array (List Bool) :=
  ("- D1 D011D1 D111D1 D0D1 D101001D1 D1001D1 D01D1 D10111D1 D1111D0 D1001D01D1 D00111D0 D011D0 D0111D01D1 \
    D00111D1 D00110011D1 D010011D1 D100D1 D001001D1 D0001D1 D111001100111D0 D01100111D0 D1001D0 D01D0 D10101 \
    D101 D11001111D11D1 D010100D11D1 D1110100011D1 D11001100111D0 D1100 D0 D11011100111D0 D11100111D0 D0111D0 \
    D01D01D1 D1101111D0 D011001100111D0 D10000111D0 D000111D0 D100100111D0 D0100111D0 D110100D0 D100D0 D0D0 \
    D001100 D0100 D111D0 D011011D1 D0011D1 D100101010101 D0101010101 D0010101 D00101 D11D1 D001 D101101111D0 \
    D0101111D0 D00011D0 D10111D0 D00100D1 D000D1 D010100D0 D000D0 D01001010101 D101010101 D11000101 D110001 \
    D1011110001101100 D11110001101100 D001101100 D0101100 D111011100100 D11100100 D1101111D11D1 D10011D11D1 \
    D011D11D1 D1110011000101 D011000101 D1100101111D0 D10011D0 D0110010001 D10111011D1 D111011D1 D000100111D0 \
    D1010101 D00011D11D1 D100D11D1 D0000100D0 D111101001D0 D0001D0 D10110111000101 D110111000101 D111000101 \
    D000010010111011D1 D1100100001011D1 D11001110011111D01D1 D01110011111D01D1 D100111D01D1 D110011011D1 \
    D011011100100 D01100100 D000100 D00001100 D0111D11D1 D01D11D1 D0001100111D0 D010001 D0001D11D1 D101001 D1001 \
    D01 D1000100D0 D00100D0 D00110111000101 D010111000101 D111100100 D10001011101100 D001011101100 D0011101100 \
    D01101100 D1001D11D1 D1111D11D1 D0100101111D0 D1010011D0 D0100000101 D1001010111D0 D01010111D0 D01111D11D1 \
    D101100 D1011010101 D01010101 D1100000101 D0000101 D101000111000101 D1000111000101 D00111000101 D001010101 \
    D01011100100 D100100100 D0100100 D0110100011D1 D000011D1 D00011000101 D100000101 D1000100011D1 D00100011D1 \
    D101011111D11D1 D1011111D11D1 D11111D11D1 D1110010101 D010101 D111101001D11D1 D0101001D11D1 D110101 \
    D1101011101100 D1011101100 D11101100 D01011001100111D0 D01001100111D0 D110010001010101 D010011011000101 \
    D110110111100100 D110111100100 D11010101 D0110111011D1 D11010100D1 D1100001D0 D0110000000101 D111111000111D0 \
    D1110110001 D01001D1 D1110111011D1 D11101000110001 D1000110001 D00110001 D01000011D0 D1111010111D0 \
    D1100100010101 D0100010101 D10100D1 D1011110000D0 D11110000D0 D11011111010111D1 D11111010111D1 \
    D100101111001D1 D1010011001D1 D10011001D1 D011001D1 D0001011100100 D10100100100 D101100101100 D0100101100 \
    D11000000 D00000 D0D11D1 D00100111D11D1 D000111D11D1 D0011100011101100 D01100011101100 D1111011001111D01D1 \
    D01011001111D01D1 D01001111D01D1 D10011D01D1 D011D01D1 D101101100 D1101100 D101000101 D00101101100 \
    D01111D01D1 D011101110111011D1 D00111011D1 D11000011D0 D001000111000101 D0000111000101 D0101011101100 \
    D10100101100 D100101100 D0001011D1 D000000101 D11011100100 D110100D11D1 D10111101010101 D111101010101 \
    D010110101 D10111011101100 D111011101100 D1010000 D110010001 D10001110111111D10111D1 D001110111111D10111D1 \
    D0110111111D10111D1 D011111D10111D1 D11111000111D0 D1110100D0 D010000100100 D1110101101100 \
    D11111111D11010111D1 D001110101101100 D0110101101100 D01111000111D0 D100000111D0 D11110110001 D00101010101 \
    D0110110001 D10110011D0 D010011D0 D0110000D11D1 D111101100 D1100101100 D00100111010111D1 D000111010111D1 \
    D11000110011D1 D10101100001 D001100001 D000011101100 D1101010000 D0010000 D1101110011000101 D0001000101 \
    D0010010111011D1 D00010111011D1 D101001011D1 D010000D1 D111111D01D1 D0001 D11111111001010111D1 D01010111D1 \
    D1110111111D01D1 D10110011D1 D110011D1 D010000011D1 D101110110001 D001011111010111D1 D0011111010111D1 \
    D1001010111D1 D000100100 D110011D0 D1100101101111D11D1 D0101101111D11D1 D0101111D11D1 D01001110001101100 \
    D0101011100101111D11D1 D0011100101111D11D1 D01100101111D11D1 D1000010101 D00010101 D01000011D11D1 \
    D1100110001 D0110001 D11100011100010000 D0011100010000 D01100010000 D11001111D01D1 D1110011100100 \
    D111000110011D0 D00110011D0 D1001011100100 D100011D1 D1001000101 D01000101 D101101101111D11D1 D0101101111D0 \
    D00001111D0 D1111001D1 D0011100100 D0010111D0 D101100001 D1100001 D1101011100010000 D1011100010000 \
    D11100010000 D10001100 D0101111011001111D01D1 D0111011001111D01D1 D01111111001010101 D101110001 D1110001 \
    D100D01D1 D011010111D1 D01011111010111D1 D00101001D1 D01000000 D100111D00111D1 D0111D00111D1 D10000110001 \
    D000110001 D1000001 D0111000111D0 D0000001101100 D110010110101 D00100111D01D1 D000111D01D1 D1000101 \
    D11010110011D0 D101000011D0 D1000011D0 D010110001 D00100101010101 D000101010101 D10101010101 \
    D00001110011000101 D11010110111100100 D10110111100100 D000D11D1 D01001111D11D1 D1010110001 D10110001 \
    D0101001D0 D000111000111D0 D1001000111D0 D10111000101 D1101101111D0 D100101110111011D1 D1010010111011D1 \
    D0100001011D1 D101011111D01D1 D1011111D01D1 D11111D01D1 D1100010101 D0100100010101 D1100110110001 \
    D000010111D0 D01000111D0 D100111000111D0 D101100010101 D11110010001 D1000010001 D00010001 \
    D11101110111111D01D1 D011111D01D1 D10000 D000 D100110010001 D11111010111D0 D110110100D0 D0101101010000 \
    D0101010000 D0111001D1 D00001111D11D1 D110101010001100 D101010001100 D1010001100 D1001011D1 D01011D1 \
    D110100D01D1 D0D01D1 D100111111D11010111D1 D0111111D11010111D1 D1001D10111D1 D01111111D11010111D1 \
    D1101111011001111D01D1 D011001011100100 D01010111000101 D101101001D01D1 D1101001D01D1 D011101010101 \
    D011001111111D11010111D1 D10011111D11010111D1 D011111D11010111D1 D011101111001D1 D1111111011010111D1 \
    D11010111D1 D0100110001 D00001 D011100100 D110001010101 D110010101100 D101010000 D0111D10111D1 \
    D10100100010000 D100100010000 D0100010000 D0111010111D0 D101001000111010011D01D1 D1001000111010011D01D1 \
    D01000111010011D01D1 D1101010110111011D1 D1010110111011D1 D10110111011D1 D110111011D1 D10011111001010101 \
    D100111001010101 D1001001010101 D001011111D11D1 D0011111D11D1 D110100011001111D01D1 D100011001111D01D1 \
    D0011001111D01D1 D010010001 D010011011D1 D110110100D11D1 D1000000000101 D0001110001010101 D10010001010101 \
    D10111011000101 D111011000101 D10101010100111D01D1 D101010100111D01D1 D1010100111D01D1 D10100111D01D1 \
    D000010000 D000110100011D1 D101100110110001 D01111010111D1 D00000100 D1100111001D1 D100010111011D1 \
    D1100001011D1 D01101111001D1 D101011110000D1 D000110000D1 D1000000D1 D01101110111111D01D1 D0110111111D01D1 \
    D1110011011D1 D11011001100111D0 D10100011100100 D011000110011D0 D01011001111D11D1 D10110100111D11010111D1 \
    D110100111D11010111D1 D100111D11010111D1 D0111D11010111D1 D11110011111D01D1 D111110010001 D011000111D0 \
    D00000111D0 D1111000011D01D1 D00011D01D1 D010100D01D1 D000D01D1 D010110100D0 D01001101100 \
    D1100100001111D01D1 D0100001111D01D1 D1110000D01D1 D000110010001 D011101001D0 D001000001 D0000001 \
    D01100011100010000 D1010101000111011D1 D10101000111011D1 D101000111011D1 D1000111011D1 D1000001101100 \
    D00001101100 D1101101111D11D1 D10001111D11D1 D001111D11D1 D00111111D01D1 D101111001D1 D001011111D01D1 \
    D01111010111D0 D011010111D0 D100101000110001 D0101000110001 D0000110001 D1001001D1 D000011100010000 \
    D11010111010011D01D1 D10111010011D01D1 D111010011D01D1 D11011111111D11010111D1 D000111111D11010111D1 \
    D0000011D11010111D1 D11100100D10111D1 D0100D10111D1 D1100100 D0101110111011D1 D0100001 \
    D00111000111010011D01D1 D00100100010110111011D1 D01001101111011001111D11D1 D10001111011001111D11D1 \
    D010111101000000D11D1 D011101000000D11D1 D0101000000D11D1 D0000000D11D1 D10000011101100 D01101000110001 \
    D1101111001D1 D00101101111D0 D001101111D0 D00000000101 D1111011011100100 D0011011111010111D1 D0000101001D1 \
    D00111010011D01D1 D011010011D01D1 D00011011D1 D010100001D1 D000001D1 D1110100D1 D00011011001111D01D1 \
    D0101110000D01D1 D0110000D01D1 D101000001 D1110000111001010101 D00000111001010101 D1110001100010101 \
    D001100010101 D1110001001 D1111000111D0 D01110010001 D001101101111D0 D11010011D01D1 D001110001 \
    D1000111101001D0 D00111101001D0 D0101111001D1 D011100101001D01D1 D0100101001D01D1 D10101100100 D0011111D01D1 \
    D101100100 D10000111001D1 D000111001D1 D0001111000111D0 D00000000111D0 D111111010111011D1 D0111010111011D1 \
    D0010111011D1 D110010101001 D1010101100 D10101100 D101111100001D0 D0111100001D0 D001000110001 \
    D110100010111D0 D100010111D0 D11101010101100 D11010100000101 D10100000101 D01110001101100 D111111D10111D1 \
    D100101001001D1 D11011101010011D0 D11101010011D0 D001001 D1010001111D11D1 D00001011101100 D01D10111D1 \
    D1000011111D01D1 D00011111D01D1 D01101110111111D10111D1 D00111111D10111D1 D0001111111001010101 \
    D0111001010101 D1100100101100 D100010111D1 D0010111D1 D00001001 D01000101100 D1110111111D10111D1 D0011000000 \
    D1111111D00111D1 D1000100011001111D01D1 D00100011001111D01D1 D000011001111D01D1 D101011111111001010111D1 \
    D100011100110110010011D1 D0011100110110010011D1 D01100110110010011D1 D1000110010011D1 D00110010011D1 \
    D010010011D1 D0100101101111D11D1 D11000001111D11D1 D10010111111D10111D1 D010111111D10111D1 D010010011D0 \
    D1010101011111D01D1 D10101011111D01D1 D0111010110100D01D1 D00110100D01D1 D001101011D011D1 D0101011D011D1 \
    D0011D011D1 D1111011D1 D0101110011000101 D00010011000101 D11010000100 D10000100 D111001001100111D0 \
    D101010101011111D01D1 D0000110100D0 D110110011011D1 D011101010011D0 D0010011D0 D01000000111D0 D100100001D0 \
    D0100001D0 D000001100111D0 D11011000110100D10111D1 D11000110100D10111D1 D00110100D10111D1 D010100D10111D1 \
    D10110100D01D1 D00000001 D11001100111001D1 D01100111001D1 D0100011100111D11D1 D111000110101001 D00110101001 \
    D010101001 D01101010101100 D001010101100 D0010101100 D110110111101101010010001001 D110111101101010010001001 \
    D111101101010010001001 D1101010010001001 D1010010001001 D10010001001 D010001001 D101010001101111D0 \
    D0010001101111D0 D00001101111D0 D11000101100 D00101100 D000101000110001 D1101011010110011D1 D1011010110011D1 \
    D11010110011D1 D0010001111D11D1 D0110000100100 D0010110001001D1 D1111110010110100D0 D001001010011D01D1 \
    D110011001010100D1 D011001010100D1 D10101011111D11D1 D100100101000011111D01D1 D0100101000011111D01D1 \
    D101011110111010111D0 D1011110111010111D0 D11110111010111D0 D111010111D0 D00100101100 D000101100 \
    D10110011100100 D110011100100 D110000101100 D011101001001D1 D0001001D1 D1101110010010111011D1 \
    D1110010010111011D1 D010010111011D1 D1100111111D10111D1 D0111111D10111D1 D11001100111D11D1 D10000111D11D1 \
    D01100100100 D10001111D0 D001111D0 D0101000011111D01D1 D0000011111D01D1 D11100001D01D1 D000001D01D1 \
    D10010110001 D010100010111D0 D111111000111D1 D1001000111D1 D01000111D1 D01010101001D1 D1000110100D11D1 \
    D00110100D11D1 D0110111101001D0 D1010D111D1 D10D111D1 DD111D1".splitOn " ").toArray.map fun s => cells s.toList

/-- The pairs `1 b` in front of a tape. -/
def pairs : List Bool → Tape → Tape
  | [], T => T
  | b :: p, T => cons true (cons b (pairs p T))

def word (j : Nat) : List Bool := states.getD j []

/-- The right side: pairs, then a short word. -/
def tp (p : List Bool) (j : Nat) : Tape := pairs p (app (word j) blank)

/-- Split off the pairs in front. -/
def split : List Bool → List Bool × List Bool
  | true :: b :: l => let (p, r) := split l; (b :: p, r)
  | [true] => ([false], [])
  | l => ([], l)

/-- Equal up to blanks at the end. -/
def same : List Bool → List Bool → Bool
  | [], [] => true
  | a :: l, [] => !a && same l []
  | [], b :: r => !b && same [] r
  | a :: l, b :: r => a == b && same l r

theorem same_ok : ∀ l r, same l r = true → app l blank = app r blank
  | [], [], _ => rfl
  | a :: l, [], h => by
    simp [same] at h; rw [app_cons, same_ok l [] h.2, h.1]; exact cons_false_blank
  | [], b :: r, h => by
    simp [same] at h; rw [app_cons, ← same_ok [] r h.2, h.1]; exact cons_false_blank.symm
  | a :: l, b :: r, h => by
    simp [same] at h; rw [app_cons, app_cons, same_ok l r h.2, h.1]

theorem split_ok : ∀ l, app l blank = pairs (split l).1 (app (split l).2 blank)
  | true :: b :: l => by simp only [split, pairs, app_cons]; rw [← split_ok l]
  | [true] => by simp [split, pairs, cons_false_blank]
  | [] => rfl
  | false :: l => by simp [split, pairs]

inductive Ent where
  | halt | fail
  | to (p : List Bool) (j : Nat)
  deriving Inhabited

/-- What the short word `j` does with `e^i a`. -/
def ent (j i : Nat) : Ent :=
  match feed i (word j) with
  | none => .fail
  | some none => .halt
  | some (some X) =>
    let (p, r) := split X
    match states.findIdx? (same r) with
    | none => .fail
    | some j' => if same r (word j') then .to p j' else .fail

def EntOk (j i : Nat) (e : Ent) : Prop :=
  ∀ W : Word, (∀ t, t < i → W t = false) → W i = true →
    match e with
    | .fail => True
    | .halt => H (app (word j) blank) W
    | .to p j' => H (tp p j') (fun t => W (t + (i + 1))) → H (app (word j) blank) W

theorem ent_ok (j i : Nat) : EntOk j i (ent j i) := by
  intro W h0 h1
  have h := feed_ok i (word j) W h0 h1
  unfold ent
  revert h
  cases feed i (word j) with
  | none => intro _; trivial
  | some x =>
    cases x with
    | none => intro h; exact h.1 rfl
    | some X =>
      intro h
      dsimp only
      cases states.findIdx? (same (split X).2) with
      | none => trivial
      | some j' =>
        by_cases hs : same (split X).2 (word j') = true
        · simp only [hs, ite_true]
          intro h'
          refine h.2 X rfl ?_
          rw [split_ok X, same_ok _ _ hs]
          exact h'
        · simp only [hs]
          trivial

def tab : Array Ent := Array.ofFn (n := states.size * 32) fun k => ent (k.val / 32) (k.val % 32)

def look (j i : Nat) : Ent := if i < 32 then tab.getD (32 * j + i) .fail else .fail

theorem look_ok (j i : Nat) : EntOk j i (look j i) := by
  unfold look
  split
  · next hi =>
    unfold tab
    by_cases h : 32 * j + i < states.size * 32
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h]
      simp only [Option.getD_some]
      rw [show (32 * j + i) / 32 = j by omega, show (32 * j + i) % 32 = i by omega]
      exact ent_ok j i
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_right h]
      intro _ _ _; trivial
  · intro _ _ _; trivial

/-! ## Sixty-three letters -/

/-- Division by `1+x`: running parity of the bits. -/
def px (z : UInt64) : UInt64 :=
  let z := z ^^^ (z <<< 1)
  let z := z ^^^ (z <<< 2)
  let z := z ^^^ (z <<< 4)
  let z := z ^^^ (z <<< 8)
  let z := z ^^^ (z <<< 16)
  z ^^^ (z <<< 32)

theorem px_ok (z : UInt64) : px z ^^^ (px z <<< 1) = z := by unfold px; bv_decide

def uw (w : UInt64) : Word := fun t => w.toBitVec.getLsbD t

theorem uw_xor (a b : UInt64) : uw (a ^^^ b) = xr (uw a) (uw b) := by funext t; simp [uw, xr]
theorem uw_shl (a : UInt64) : Agr 64 (uw (a <<< 1)) (sh 1 (uw a)) := by
  intro t ht
  simp only [uw, sh, UInt64.toBitVec_shiftLeft]
  rw [show (1 : UInt64).toBitVec % 64 = 1#64 by decide]
  rw [BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
  simp [ht]
theorem uw_shr (a : UInt64) : uw (a >>> 1) = fun t => uw a (t + 1) := by
  funext t
  simp only [uw, UInt64.toBitVec_shiftRight]
  rw [show (1 : UInt64).toBitVec % 64 = 1#64 by decide]
  rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  simp [Nat.add_comm]

theorem uw_px (z : UInt64) : Agr 64 (pw 1 (uw (px z))) (uw z) := by
  intro t ht
  have h : uw z t = uw (px z ^^^ (px z <<< 1)) t := by rw [px_ok]
  rw [h, uw_xor]
  exact (Agr.xr (A := uw (px z)) (fun _ _ => rfl) (uw_shl (px z)) t ht).symm

/-- The number of `e` in front, and the word behind the first `a`. -/
def tz : Nat → UInt64 → Nat → Nat × UInt64
  | 0, w, i => (i, w)
  | f + 1, w, i => if w &&& 1 = 1 then (i, w >>> 1) else tz f (w >>> 1) (i + 1)

theorem uw_low (w : UInt64) : uw w 0 = decide (w &&& 1 = 1) := by
  have : (w &&& 1 = 1) ↔ w.toBitVec.getLsbD 0 = true := by
    constructor
    · intro h; bv_decide
    · intro h; bv_decide
  simp only [uw]
  by_cases h : w &&& 1 = 1
  · simp [h, this.1 h]
  · simp only [h, decide_false]
    cases h' : w.toBitVec.getLsbD 0
    · rfl
    · exact absurd (this.2 h') h

theorem tz_ok (f : Nat) : ∀ w i, i ≤ (tz f w i).1 ∧ ((tz f w i).1 < i + f →
    (∀ t, t < (tz f w i).1 - i → uw w t = false) ∧ uw w ((tz f w i).1 - i) = true ∧
    uw (tz f w i).2 = fun t => uw w (t + ((tz f w i).1 - i + 1))) := by
  induction f with
  | zero => intro w i; simp [tz]
  | succ f ih =>
    intro w i
    unfold tz
    split
    · next h =>
      refine ⟨Nat.le_refl _, fun _ => ⟨fun t ht => by simp at ht, ?_, ?_⟩⟩
      · simp [uw_low, h]
      · simp [uw_shr]
    · next h =>
      obtain ⟨h1, h2⟩ := ih (w >>> 1) (i + 1)
      refine ⟨by omega, fun hf => ?_⟩
      obtain ⟨h3, h4, h5⟩ := h2 (by omega)
      generalize tz f (w >>> 1) (i + 1) = z at *
      rw [uw_shr] at h3 h4 h5
      have e : z.1 - i = z.1 - (i + 1) + 1 := by omega
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · cases t with
        | zero => simp [uw_low, h]
        | succ t => exact h3 t (by omega)
      · rw [e]; exact h4
      · rw [h5, e]; rfl

inductive Res where
  | halt | fail
  | ok (d m C : Nat) (p : List Bool) (j : Nat)

/-- What a result says about the word `W` fed to the right side `s`. -/
def Sp (s : Tape) (W : Word) : Res → Prop
  | .halt => H s W
  | .fail => True
  | .ok d m C p j => ∃ W', Rel d 0 m (nw C) W W' ∧ (H (tp p j) W' → H s W)

/-- Follow the letters in `w` (`k` of them known) down until 40 are left.  The tie so far is
`x^a (1+x)^m V = x^b W + C`, and `P = x^a (1+x)^m`. -/
def leaf : Nat → UInt64 → Nat → Nat → Nat → Nat → Nat → Nat → List Bool → Nat → Res
  | 0, _, _, _, _, _, _, _, _, _ => .fail
  | f + 1, w, k, a, b, m, C, P, p, j =>
    if k ≤ 40 ∧ b < a then
      let C' := C >>> b
      if C' <<< b = C then .ok (a - b) m C' p j else .fail
    else
      match p with
      | false :: p => leaf f (px ((w <<< 1) ^^^ 1)) (min 63 (k + 1)) a (b + 1) (m + 1) ((C <<< 1) ^^^ P) (P ^^^ (P <<< 1)) p j
      | true :: p => leaf f (px w) k a b (m + 1) C (P ^^^ (P <<< 1)) p j
      | [] =>
        let z := tz 63 w 0
        if z.1 < k then
          match look j z.1 with
          | .halt => .halt
          | .fail => .fail
          | .to p' j' => leaf f z.2 (k - (z.1 + 1)) (a + (z.1 + 1)) b m (C ^^^ (P <<< z.1)) (P <<< (z.1 + 1)) p' j'
        else .fail

theorem nw_P {a m P : Nat} (hP : nw P = sh a (pw m one)) : nw (P ^^^ (P <<< 1)) = sh a (pw (m + 1) one) := by
  rw [nw_xor, nw_shl, hP, sh_sh, Nat.add_comm, ← sh_sh, ← sh_xr]; rfl

theorem leaf_ok (f : Nat) : ∀ w k a b m C P p j (s : Tape) (W V : Word), k ≤ 63 → Agr k V (uw w) →
    Rel a b m (nw C) W V → nw P = sh a (pw m one) → (H (tp p j) V → H s W) →
    Sp s W (leaf f w k a b m C P p j) := by
  induction f with
  | zero => intros; trivial
  | succ f ih =>
    intro w k a b m C P p j s W V hk hw hr hP hs
    unfold leaf
    split
    · next hc =>
      dsimp only
      split
      · next e =>
        refine ⟨V, ?_, hs⟩
        apply Rel.cancel (b := b)
        rw [← nw_shl, e, show a - b + b = a by omega]
        exact hr
      · trivial
    · split
      · next p =>
        refine ih _ _ _ _ _ _ _ _ _ s W (O0 V) (by omega) ?_ ?_ (nw_P hP) (fun h => hs (H_p0 h))
        · apply Agr.cancel
          intro t ht
          rw [pw_O0, uw_px _ t (by omega), uw_xor]
          have h1 := uw_shl w t (by omega)
          have e1 : uw 1 t = one t := by
            cases t with
            | zero => rfl
            | succ t =>
              simp [uw, one, BitVec.getLsbD_one]
          simp only [xr, h1, e1, sh]
          split
          · simp
          · rw [hw _ (by omega), Bool.xor_comm]
        · rw [nw_xor, nw_shl, hP]; exact hr.O0
      · next p =>
        refine ih _ _ _ _ _ _ _ _ _ s W (O1 V) hk ?_ hr.O1 (nw_P hP) (fun h => hs (H_p1 h))
        apply Agr.cancel
        intro t ht
        rw [pw_O1, uw_px _ t (by omega)]
        exact hw t ht
      · dsimp only
        split
        · next hz =>
          obtain ⟨-, h2⟩ := tz_ok 63 w 0
          obtain ⟨h3, h4, h5⟩ := h2 (by omega)
          generalize tz 63 w 0 = z at *
          simp only [Nat.sub_zero] at h3 h4 h5
          have h0 : ∀ t, t < z.1 → V t = false := fun t ht => by rw [hw t (by omega)]; exact h3 t ht
          have h1 : V z.1 = true := by rw [hw _ hz]; exact h4
          have hl := look_ok j z.1 V h0 h1
          split
          · next e => rw [e] at hl; exact hs hl
          · trivial
          · next p' j' e =>
            rw [e] at hl
            refine ih _ _ _ _ _ _ _ _ _ s W _ (by omega) ?_ ?_ ?_ (fun h => hs (hl h))
            · intro t ht; rw [h5]; exact hw _ (by omega)
            · rw [nw_xor, nw_shl, hP]; exact hr.drop h0 h1
            · rw [nw_shl, hP, sh_sh, Nat.add_comm]
        · trivial

/-! ## Doubling -/

/-- Follow `2^(r+6)` letters, the bits of `w`. -/
def go : Nat → Nat → List Bool → Nat → Res
  | 0, w, p, j => leaf 4000 w.toUInt64 63 0 0 0 0 1 p j
  | r + 1, w, p, j =>
    let h := 2 ^ (r + 6)
    let mask := 1 <<< h - 1
    match go r (w &&& mask) p j with
    | .halt => .halt
    | .fail => .fail
    | .ok d m C p1 j1 =>
      let K := if m ≤ 2 * h then r + 7 else r + 9
      if d ≤ h ∧ m ≤ 2 ^ K then
        match go r ((mulp (2 ^ K - m) 1 (w ^^^ C) >>> d) &&& mask) p1 j1 with
        | .halt => .halt
        | .fail => .fail
        | .ok d2 m2 C2 p2 j2 => .ok (d + d2) (m + m2) (C ^^^ (mulp m 1 C2 <<< d)) p2 j2
      else .fail

theorem Agr.mask {n h : Nat} {W : Word} {w : Nat} (hW : Agr n W (nw w)) (hn : h ≤ n) :
    Agr h W (nw (w &&& (1 <<< h - 1))) := by
  intro t ht
  rw [hW t (by omega), Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  simp [nw, Nat.testBit_mod_two_pow, ht]

theorem go_ok (r : Nat) : ∀ w p j (W : Word), Agr (2 ^ (r + 6)) W (nw w) → Sp (tp p j) W (go r w p j) := by
  induction r with
  | zero =>
    intro w p j W hW
    refine leaf_ok _ _ _ _ _ _ _ _ _ _ _ W W (Nat.le_refl _) ?_ ?_ ?_ id
    · intro t ht
      rw [hW t (by omega)]
      show w.testBit t = (BitVec.ofNat 64 w).getLsbD t
      rw [BitVec.getLsbD_ofNat]
      simp [show t < 64 by omega]
    · rw [nw_zero]; exact Rel.start W
    · rw [nw_one, sh_zero]; rfl
  | succ r ih =>
    intro w p j W hW
    have e2 : 2 ^ (r + 1 + 6) = 2 * 2 ^ (r + 6) := by rw [show r + 1 + 6 = (r + 6) + 1 by omega, Nat.pow_succ]; omega
    have h1 := ih _ p j W (hW.mask (h := 2 ^ (r + 6)) (by omega))
    unfold go
    dsimp only
    split
    · next e => rw [e] at h1; exact h1
    · trivial
    · next d m C p1 j1 e =>
      rw [e] at h1
      obtain ⟨W1, hr, hs⟩ := h1
      generalize hK : (if m ≤ 2 * 2 ^ (r + 6) then r + 7 else r + 9) = K
      split
      · next hc =>
        have hKn : 2 ^ (r + 1 + 6) ≤ 2 ^ K := by
          apply Nat.pow_le_pow_right (by omega); rw [← hK]; split <;> omega
        have hw1 := step_word hKn hc.2 hW hr
        have h2 := ih _ p1 j1 W1 (hw1.mask (h := 2 ^ (r + 6)) (by omega))
        split
        · next e => rw [e] at h2; exact hs h2
        · trivial
        · next d2 m2 C2 p2 j2 e =>
          rw [e] at h2
          obtain ⟨W2, hr2, hs2⟩ := h2
          refine ⟨W2, ?_, fun h => hs (hs2 h)⟩
          have e3 : nw (mulp m 1 C2) = pw m (nw C2) := by simpa using nw_mulp m 0 C2
          rw [nw_xor, nw_shl, e3]
          exact hr.comp hr2
      · trivial

def isHalt : Res → Bool
  | .halt => true
  | _ => false

/-- If the calculation from `1 0 0 0 …` under `e e e …` ends in a halt, the machine halts. -/
theorem halts_of_go (r : Nat) (h : (word 0 == [] && isHalt (go r 0 [false] 0)) = true) : HaltsFromBlank := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h1 := go_ok r 0 [false] 0 (fun _ => false) (fun t _ => by simp [nw])
  have h2 : tp [false] 0 = P0 blank := by simp [tp, pairs, h.1]
  apply halts_of_H
  rw [← h2]
  cases e : go r 0 [false] 0 with
  | halt => rw [e] at h1; exact h1
  | fail => rw [e] at h; exact absurd h.2 (by simp [isHalt])
  | ok => rw [e] at h; exact absurd h.2 (by simp [isHalt])

end H143478
