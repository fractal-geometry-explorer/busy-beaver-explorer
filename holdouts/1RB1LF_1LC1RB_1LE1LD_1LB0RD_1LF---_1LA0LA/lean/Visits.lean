import Rules
import TM.DigitVisit

/-!
# The visits of the growing end, for every word of pairs

The moves of `Rules.lean` in the form that `tools/lean/TM/DigitVisit.lean` asks for (`moves`).  With them, for every word of
digits and every tape to the left, a visit does what the recursion `G (a T) = 0^a h(T)`, `h() = 2`, `h(0 a T) = (3 + a) T`,
`h(k T) = 1 + G^k(2 + T)` says (`Hit.nil`, `Hit.zero`, `Hit.pos`, `Vis.run` there), as long as no hit reaches the last digit.
-/

namespace H34090

open TM TM.DigitVisit

/-- The head's moves over pairs. -/
theorem moves : Moves trans .F .B where
  reflect L R := (Run.of (reflect L R)).le (by omega)
  flipX b L R := match b with
    | false => (Run.of (flipX0 L R)).le (by omega)
    | true => (Run.of (flipX1 L R)).le (by omega)
  flipY b L R := match b with
    | false => (Run.of (flipY0 L R)).le (by omega)
    | true => (Run.of (flipY1 L R)).le (by omega)
  right L R := Run.of (n := 1) rfl
  turn b L R := match b with
    | false => (Run.of (turn0 L R)).le (by omega)
    | true => (Run.of (turn1 L R)).le (by omega)
  digit1 L R := (Run.of (digit1 L R)).le (by omega)
  digit k L R := (Run.of (digit k L R)).le (by omega)
  last b L := match b with
    | false => (Run.of (show steps 9 ⟨cons true (cons true (cons false L)), blank, .B⟩ =
        some ⟨L, app [false, true, true, true, true] blank, .F⟩ from rfl)).le (by omega)
    | true => (Run.of (show steps 9 ⟨cons true (cons true (cons true L)), blank, .B⟩ =
        some ⟨L, app [true, true, true, true, true] blank, .F⟩ from rfl)).le (by omega)

/-- One visit in front of a word of digits, by the recursion. -/
theorem visit {f : Nat} {S S' : Word} (h : visits (DigitVisit.hit f) 1 S = some S') :
    Run trans 0 (top .F S.digits) (top .F S'.digits) := visits_run moves h

end H34090
