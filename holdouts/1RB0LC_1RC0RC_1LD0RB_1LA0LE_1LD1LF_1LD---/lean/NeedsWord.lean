import Machine
import TM.NeedsWord

/-! # 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---: a halt needs 111 on the tape

Written by `tools/foursweep/gen_needs_word.py`: a certificate with 750 situations, checked by the kernel against
`TM.NeedsWord`.  `halt_needs_word`: if the run from blank tape halts, then it visits the right end (state C on a 1,
blank tape beyond), and at the last visit 111 stands on the tape, read from the head to the left. -/

namespace H83065

open TM OneSweep
open TM.Untouched (Tree)

/-- The table with left and right exchanged. -/
def mirrored : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .L, .B)
  | .A, true => some (false, .R, .C)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .L, .C)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .L, .B)
  | .D, false => some (true, .R, .A)
  | .D, true => some (false, .R, .E)
  | .E, false => some (true, .R, .D)
  | .E, true => some (true, .R, .F)
  | .F, false => some (true, .R, .D)
  | .F, true => none

theorem mirrored_ok : ∀ q b, trans q b = (mirrored q b).map (fun t => (t.1, t.2.1.flip, t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

def gramsL : Tree := (.n (.n (.n (.n .e 4 [1] .e) 5 [1] .e) 17 [0, 1, 2] (.n .e 20 [0, 1] .e)) 21 [0, 1] (.n (.n (.n .e
  36 [2] .e) 37 [2] .e) 41 [2] (.n .e 42 [2] .e)))

def gramsR : Tree := (.n (.n (.n (.n (.n .e 0 [0, 1] .e) 1 [0, 1] (.n .e 4 [0, 1, 2] .e)) 5 [0, 1, 2] (.n (.n .e 16 [0,
  1, 2, 3] .e) 17 [0, 1, 2, 3] .e)) 20 [0] (.n (.n (.n .e 33 [2, 3] .e) 36 [2, 3] .e) 40 [2, 3] (.n (.n .e 41 [2, 3]
  .e) 42 [2, 3] .e))) 43 [2, 3] (.n (.n (.n (.n .e 44 [2, 3] .e) 45 [2, 3] .e) 46 [2, 3] (.n (.n .e 47 [2, 3] .e) 52
  [2, 3] .e)) 56 [2, 3] (.n (.n (.n .e 57 [2, 3] .e) 58 [2, 3] .e) 59 [2, 3] (.n (.n .e 61 [2] .e) 62 [2] .e))))

def confA0 : Tree := (.n (.n (.n (.n (.n (.n .e 0 [21, 85, 149] .e) 1 [21, 85, 149] .e) 4 [21, 85, 149, 165] (.n .e 16
  [21, 85, 149] .e)) 17 [21, 85, 149] (.n (.n .e 20 [21, 85, 149, 165] .e) 64 [21, 85, 149] (.n .e 65 [21, 85, 149]
  .e))) 68 [21, 85, 149, 165] (.n (.n (.n (.n .e 80 [21, 85, 149] .e) 81 [21, 85, 149] .e) 132 [21, 85, 149, 165] (.n
  .e 144 [21, 85, 149] .e)) 145 [21, 85, 149] (.n (.n .e 161 [21, 85, 149] .e) 164 [21, 85, 149, 165] (.n .e 170 [21,
  69] .e)))) 171 [21, 69] (.n (.n (.n (.n (.n .e 174 [21, 69] .e) 175 [21, 69] .e) 180 [21, 85, 149, 165] (.n .e 186
  [21, 69] .e)) 187 [21, 69] (.n (.n .e 190 [21, 69] .e) 208 [21, 85, 149] (.n .e 209 [21, 85, 149] .e))) 225 [21, 85,
  149] (.n (.n (.n (.n .e 228 [21, 85, 149, 165] .e) 234 [21, 69] .e) 235 [21, 69] (.n .e 238 [21, 69] .e)) 239 [21,
  69] (.n (.n .e 244 [21, 85, 149, 165] .e) 250 [21, 69] (.n .e 251 [21, 69] .e)))))

def confA1 : Tree := (.n (.n (.n (.n .e 170 [21, 69] .e) 171 [21, 69] .e) 174 [21, 69] (.n (.n .e 186 [21, 69] .e) 187
  [21, 69] .e)) 190 [21, 69] (.n (.n (.n .e 234 [21, 69] .e) 235 [21, 69] .e) 238 [21, 69] (.n (.n .e 250 [21, 69] .e)
  251 [21, 69] .e)))

def confB0 : Tree := (.n (.n (.n (.n .e 0 [17, 21, 69, 81, 85, 145, 169] .e) 4 [17, 21, 69, 81, 85, 145, 169] (.n .e 64
  [17, 21, 69, 81, 85, 145, 169] .e)) 68 [17, 21, 69, 81, 85, 145, 169] (.n (.n .e 144 [17, 21, 69, 81, 85, 145, 169]
  .e) 168 [21, 69, 85, 170] .e)) 169 [170] (.n (.n (.n .e 172 [170] .e) 184 [21, 69, 85, 170] (.n .e 208 [17, 21, 69,
  81, 85, 145, 169] .e)) 232 [21, 69, 85, 170] (.n (.n .e 236 [170] .e) 248 [21, 69, 85, 170] .e)))

def confB1 : Tree := (.n (.n (.n (.n (.n .e 0 [17, 20, 21, 68, 69, 81, 84, 85, 145, 164] .e) 1 [21, 69, 85, 165] (.n .e
  4 [17, 20, 21, 68, 69, 81, 84, 85, 145, 164] .e)) 5 [21, 69, 85, 165] (.n (.n .e 16 [17, 20, 21, 68, 69, 81, 84, 85,
  145, 164, 170] .e) 17 [21, 69, 85, 165, 169] .e)) 64 [17, 20, 21, 68, 69, 81, 84, 85, 145, 164] (.n (.n (.n .e 65
  [21, 69, 85, 165] .e) 68 [17, 20, 21, 68, 69, 81, 84, 85, 145, 164] .e) 69 [21, 69, 85, 165] (.n (.n .e 80 [17, 20,
  21, 68, 69, 81, 84, 85, 145, 164, 170] .e) 81 [21, 69, 85, 165, 169] .e))) 132 [17, 20, 21, 68, 69, 81, 84, 85, 145,
  164] (.n (.n (.n (.n .e 133 [21, 69, 85, 165] .e) 144 [20, 68, 84, 164] (.n .e 145 [21, 69, 85, 165, 169] .e)) 169
  [17, 69, 81, 145] (.n (.n .e 173 [17, 69, 81, 145] .e) 185 [17, 69, 81, 145] .e)) 189 [17, 69, 81, 145] (.n (.n (.n
  .e 208 [20, 68, 84, 164] .e) 209 [21, 69, 85, 165, 169] .e) 233 [17, 69, 81, 145] (.n (.n .e 237 [17, 69, 81, 145]
  .e) 249 [17, 69, 81, 145] .e))))

def confC0 : Tree := (.n (.n (.n (.n (.n .e 0 [17, 21, 69, 81, 85, 145, 169] .e) 16 [17, 21, 69, 81, 85, 145, 169] .e)
  64 [17, 21, 69, 81, 85, 145, 169, 170] (.n (.n .e 161 [170] .e) 165 [170] .e)) 170 [20, 84] (.n (.n (.n .e 171 [20,
  84] .e) 174 [20, 84] .e) 175 [20, 84] (.n .e 177 [170] .e))) 186 [20, 84] (.n (.n (.n (.n .e 187 [20, 84] .e) 190
  [20, 84] .e) 225 [170] (.n .e 234 [20, 84] .e)) 235 [20, 84] (.n (.n (.n .e 238 [20, 84] .e) 239 [20, 84] .e) 250
  [20, 84] (.n .e 251 [20, 84] .e))))

def confC1 : Tree := (.n (.n (.n (.n (.n .e 0 [17, 20, 21, 68, 69, 81, 84, 85, 145, 164] .e) 1 [17, 20, 21, 68, 69, 81,
  84, 85, 145, 164, 170] .e) 4 [17, 21, 69, 81, 85, 145, 169] (.n (.n .e 16 [17, 20, 21, 68, 69, 81, 84, 85, 145, 164]
  .e) 17 [17, 20, 21, 68, 69, 81, 84, 85, 145, 164, 170] .e)) 20 [17, 21, 69, 81, 85, 145, 169] (.n (.n (.n .e 64 [17,
  20, 21, 68, 69, 81, 84, 85, 145, 164] .e) 65 [17, 20, 21, 68, 69, 81, 84, 85, 145, 164, 170] .e) 68 [17, 21, 69, 81,
  85, 145, 169, 170] (.n (.n .e 161 [17, 21, 69, 81, 85, 145] .e) 164 [17, 20, 68, 81, 84, 145, 164] .e))) 170 [20, 84]
  (.n (.n (.n (.n .e 174 [20, 84] .e) 180 [17, 20, 68, 81, 84, 145, 164] .e) 186 [20, 84] (.n (.n .e 190 [20, 84] .e)
  225 [17, 21, 69, 81, 85, 145] .e)) 228 [17, 20, 68, 81, 84, 145, 164] (.n (.n (.n .e 234 [20, 84] .e) 238 [20, 84]
  .e) 244 [17, 20, 68, 81, 84, 145, 164] (.n .e 250 [20, 84] .e))))

def confD0 : Tree := (.n (.n (.n (.n (.n .e 0 [21, 69, 85, 165] .e) 4 [21, 69, 85, 165] .e) 16 [21, 69, 85, 165, 169]
  (.n (.n .e 64 [21, 69, 85, 165] .e) 68 [21, 69, 85, 165] .e)) 80 [21, 69, 85, 165, 169] (.n (.n (.n .e 132 [21, 69,
  85, 165] .e) 144 [21, 69, 85, 165, 169] .e) 170 [17, 69, 81, 145] (.n (.n .e 171 [17, 69, 81, 145] .e) 174 [17, 69,
  81, 145] .e))) 175 [17, 69, 81, 145] (.n (.n (.n (.n .e 186 [17, 69, 81, 145] .e) 187 [17, 69, 81, 145] .e) 190 [17,
  69, 81, 145] (.n (.n .e 208 [21, 69, 85, 165, 169] .e) 234 [17, 69, 81, 145] .e)) 235 [17, 69, 81, 145] (.n (.n (.n
  .e 238 [17, 69, 81, 145] .e) 239 [17, 69, 81, 145] .e) 250 [17, 69, 81, 145] (.n .e 251 [17, 69, 81, 145] .e))))

def confD1 : Tree := (.n (.n (.n (.n (.n .e 168 [169] .e) 169 [169] .e) 170 [17, 69, 81, 145] (.n .e 171 [17, 69, 81]
  .e)) 172 [169] (.n (.n (.n .e 174 [17, 69, 81, 145] .e) 184 [169] .e) 186 [17, 69, 81, 145] (.n .e 187 [17, 69, 81]
  .e))) 190 [17, 69, 81, 145] (.n (.n (.n (.n .e 232 [169] .e) 233 [169] .e) 234 [17, 69, 81, 145] (.n .e 235 [17, 69,
  81] .e)) 236 [169] (.n (.n (.n .e 238 [17, 69, 81, 145] .e) 248 [169] .e) 250 [17, 69, 81, 145] (.n .e 251 [17, 69,
  81] .e))))

def confE0 : Tree := (.n (.n (.n (.n .e 170 [20, 68, 164] .e) 171 [20, 68, 164] (.n .e 174 [20, 68, 164] .e)) 175 [20,
  68] (.n (.n .e 186 [20, 68, 164] .e) 187 [20, 68, 164] .e)) 190 [20, 68, 164] (.n (.n (.n .e 234 [20, 68, 164] .e)
  235 [20, 68, 164] (.n .e 238 [20, 68, 164] .e)) 239 [20, 68] (.n (.n .e 250 [20, 68, 164] .e) 251 [20, 68, 164] .e)))

def confE1 : Tree := (.n (.n (.n .e 170 [20, 68, 164] .e) 174 [20, 68] (.n .e 186 [20, 68, 164] .e)) 190 [20, 68] (.n
  (.n .e 234 [20, 68, 164] .e) 238 [20, 68] (.n .e 250 [20, 68, 164] .e)))

def confF0 : Tree := (.n (.n (.n (.n .e 170 [17, 81, 145] .e) 171 [17, 81] (.n .e 174 [17, 81, 145] .e)) 175 [17, 81]
  (.n (.n .e 186 [17, 81, 145] .e) 187 [17, 81] .e)) 190 [17, 81, 145] (.n (.n (.n .e 234 [17, 81, 145] .e) 235 [17,
  81] (.n .e 238 [17, 81, 145] .e)) 239 [17, 81] (.n (.n .e 250 [17, 81, 145] .e) 251 [17, 81] .e)))

def cert : Cert St where
  a := 3
  b := 3
  gl := gramsL
  gr := gramsR
  hd := true
  conf q h := match q, h with
    | .A, false => confA0
    | .A, true => confA1
    | .B, false => confB0
    | .B, true => confB1
    | .C, false => confC0
    | .C, true => confC1
    | .D, false => confD0
    | .D, true => confD1
    | .E, false => confE0
    | .E, true => confE1
    | .F, false => confF0
    | _, _ => .e

/-- The word a halt needs: 111. -/
def needed : List Bool := [true, true, true]

set_option maxRecDepth 100000 in
theorem okA : cert.check mirrored .C .A = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem okB : cert.check mirrored .C .B = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem okC : cert.check mirrored .C .C = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem okD : cert.check mirrored .C .D = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem okE : cert.check mirrored .C .E = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem okF : cert.check mirrored .C .F = true := by decide +kernel

theorem cert_ok : ∀ q, cert.check mirrored .C q = true
  | .A => okA
  | .B => okB
  | .C => okC
  | .D => okD
  | .E => okE
  | .F => okF

set_option maxRecDepth 100000 in
theorem cert_start : cert.start mirrored .C true (lacksNear needed true) (lacks needed) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_blank : cert.start mirrored .A false onlyBlank onlyBlank = true := by decide +kernel

/-- If the run from blank tape halts after `n` steps, then at its last visit of the right end, after `m` steps, 111
stands on the tape, read from the head to the left. -/
theorem halt_needs_word {n : Nat} {d : Config} (hs : steps n init = some d) (hh : step d = none) :
    ∃ m e, m ≤ n ∧ steps m init = some e ∧ AtRightEnd .C true e ∧ Occurs needed (leftward e) ∧
      ∀ k x, 0 < k → k ≤ n - m → steps k e = some x → ¬ AtRightEnd .C true x :=
  OneSweep.halt_needs_word_mirror mirrored_ok cert_ok cert_start cert_blank hs hh

end H83065
