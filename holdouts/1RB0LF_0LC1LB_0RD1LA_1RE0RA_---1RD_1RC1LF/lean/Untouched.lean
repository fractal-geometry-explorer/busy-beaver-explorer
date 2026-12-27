import Machine
import TM.Untouched

/-! # 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF can only halt on untouched tape

Written by `tools/haltside/lean_cert.py`.  `halt_untouched`: if the run from blank tape halts, then at the halt the cell
under the head and all cells to its right have never been visited (`none` on the marked tape of `TM.Untouched`).
The certificate has 176 situations with 2 cells on each side; the kernel checks it. -/

namespace H147101

open TM TM.Untouched

namespace Untouched

def gramsL : Tree := (.n (.n .e 0 [0, 1, 2] .e) 1 [0, 1, 2] (.n .e 2 [2] .e))

def gramsR : Tree := (.n (.n .e 0 [1, 2] .e) 1 [0, 1] (.n .e 2 [2] .e))

def confA0 : Tree := (.n (.n (.n .e 0 [1, 5, 10] .e) 1 [1] (.n .e 4 [1, 5, 10] .e)) 5 [1] (.n (.n .e 8 [1] .e) 9 [1]
  (.n .e 10 [1] .e)))

def confA1 : Tree := (.n (.n (.n .e 0 [1, 4, 5, 8] .e) 1 [1, 5] (.n .e 4 [1, 4, 5, 8] .e)) 5 [1, 5] (.n (.n .e 8 [1, 5]
  .e) 9 [1, 5] (.n .e 10 [1, 5] .e)))

def confA2 : Tree := (.n .e 10 [1, 10] .e)

def confB0 : Tree := (.n (.n (.n .e 0 [5] .e) 1 [5] (.n .e 4 [5] .e)) 5 [5] (.n (.n .e 8 [5] .e) 9 [5] (.n .e 10 [5]
  .e)))

def confB1 : Tree := (.n (.n (.n .e 0 [1, 5] .e) 1 [1, 4, 5, 8] (.n .e 4 [1, 5] .e)) 5 [1, 4, 5, 8] (.n (.n .e 8 [1, 5]
  .e) 9 [1, 4, 5, 8] (.n .e 10 [1, 5] .e)))

def confB2 : Tree := (.n (.n .e 1 [10] .e) 9 [10] (.n .e 10 [5] .e))

def confC0 : Tree := (.n (.n (.n .e 0 [4] .e) 1 [1, 4, 5, 8] (.n .e 4 [4] .e)) 5 [1, 4, 5, 8] (.n (.n .e 8 [4] .e) 9
  [1, 4, 5] (.n .e 10 [4] .e)))

def confC1 : Tree := (.n (.n (.n .e 0 [4, 8] .e) 1 [1, 4, 5, 8] (.n .e 4 [4, 8] .e)) 5 [1, 4, 5, 8] (.n (.n .e 8 [4, 8]
  .e) 9 [1, 4, 5, 8] (.n .e 10 [4, 8] .e)))

def confC2 : Tree := (.n .e 10 [4] .e)

def confD0 : Tree := (.n (.n (.n .e 0 [1, 5] .e) 4 [1, 5, 10] .e) 5 [1, 5, 10] (.n .e 8 [1, 5] .e))

def confD1 : Tree := (.n (.n .e 4 [1, 4, 5, 8] .e) 5 [1, 4, 5, 8] .e)

def confE1 : Tree := (.n (.n .e 1 [1, 4, 5, 8] .e) 5 [1, 4, 5, 8] .e)

def confE2 : Tree := (.n (.n .e 1 [10] .e) 5 [10] .e)

def confF0 : Tree := (.n (.n (.n .e 0 [0, 1, 4, 5] .e) 1 [0, 1, 4, 5] (.n .e 4 [0, 1, 4, 5] .e)) 5 [0, 1, 4, 5] (.n (.n
  .e 8 [0, 1, 4, 5] .e) 9 [0, 1, 4, 5] (.n .e 10 [1, 4, 5] .e)))

def confF1 : Tree := (.n (.n (.n .e 0 [1, 4, 5] .e) 1 [1, 4, 5] (.n .e 4 [1, 4, 5] .e)) 5 [1, 4, 5] (.n (.n .e 8 [1, 4,
  5] .e) 9 [1, 4, 5] (.n .e 10 [1, 4, 5] .e)))

def confF2 : Tree := (.n .e 10 [1, 4, 5] .e)

def cert : Cert St where
  m := 1
  side d := d == true
  grams d := if d then gramsR else gramsL
  conf q h := match q, h with
    | .A, 0 => confA0
    | .A, 1 => confA1
    | .A, 2 => confA2
    | .B, 0 => confB0
    | .B, 1 => confB1
    | .B, 2 => confB2
    | .C, 0 => confC0
    | .C, 1 => confC1
    | .C, 2 => confC2
    | .D, 0 => confD0
    | .D, 1 => confD1
    | .E, 1 => confE1
    | .E, 2 => confE2
    | .F, 0 => confF0
    | .F, 1 => confF1
    | .F, 2 => confF2
    | _, _ => .e

set_option maxRecDepth 100000 in
theorem cert_ok : ∀ q, cert.check trans q = true := by
  intro q; cases q <;> decide +kernel

theorem cert_start : cert.start .A = true := by decide +kernel

end Untouched

theorem halt_untouched {n : Nat} {c : Config} (hs : steps n init = some c) (hh : step c = none) :
    ∃ d, msteps trans n (minit .A) = some d ∧ forget d = c ∧ d.r 0 = none ∧ ∀ i, d.r i = none := by
  obtain ⟨d, h1, h2, h3, h4⟩ := Cert.halt_from_blank Untouched.cert_ok Untouched.cert_start hs hh
  rcases h4 with ⟨a, h⟩ | ⟨a, h⟩
  · exact ⟨d, h1, h2, h3, h⟩
  · exact absurd a (by decide)

end H147101
