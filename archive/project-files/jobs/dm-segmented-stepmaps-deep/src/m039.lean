notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mA
  | mC
deriving DecidableEq,  Repr



inductive Q59 where
  | q0
  | q1
  | q2
  | q3
  | q4
  | q5
  | q6
  | q7
  | q8
  | q9
  | q10
  | q11
  | q12
  | q13
  | q14
  | q15
  | q16
  | q17
  | q18
  | q19
  | q20
  | q21
  | q22
  | q23
  | q24
  | q25
  | q26
  | q27
  | q28
  | q29
  | q30
  | q31
  | q32
  | q33
  | q34
  | q35
  | q36
  | q37
  | q38
  | q39
  | q40
  | q41
  | q42
  | q43
  | q44
  | q45
  | q46
  | q47
  | q48
  | q49
  | q50
  | q51
  | q52
  | q53
  | q54
  | q55
  | q56
  | q57
  | q58
deriving DecidableEq,  Repr



def lWord : Bool → List (Fin 2)
  | false => [0]
  | true => [1]



def rWord : Bool → List (Fin 2)
  | false => [1]
  | true => [0, 1]



def oneRuns : ℕ → List Bool → List Bool
  | 0, Rs => Rs
  | k + 1, Rs => false :: oneRuns k Rs



def zeroRuns : ℕ → List Bool → List Bool
  | 0, Ls => Ls
  | k + 1, Ls => zeroRuns k (false :: Ls)



def dfaStep0 : Q59 → Q59
  | .q0 => .q10
  | .q1 => .q12
  | .q2 => .q13
  | .q3 => .q14
  | .q4 => .q15
  | .q5 => .q16
  | .q6 => .q17
  | .q7 => .q19
  | .q8 => .q21
  | .q9 => .q23
  | .q10 => .q24
  | .q11 => .q11
  | .q12 => .q14
  | .q13 => .q15
  | .q14 => .q16
  | .q15 => .q15
  | .q16 => .q15
  | .q17 => .q27
  | .q18 => .q29
  | .q19 => .q16
  | .q20 => .q31
  | .q21 => .q27
  | .q22 => .q33
  | .q23 => .q34
  | .q24 => .q35
  | .q25 => .q36
  | .q26 => .q37
  | .q27 => .q38
  | .q28 => .q39
  | .q29 => .q41
  | .q30 => .q42
  | .q31 => .q43
  | .q32 => .q8
  | .q33 => .q44
  | .q34 => .q45
  | .q35 => .q35
  | .q36 => .q46
  | .q37 => .q47
  | .q38 => .q35
  | .q39 => .q21
  | .q40 => .q48
  | .q41 => .q49
  | .q42 => .q50
  | .q43 => .q11
  | .q44 => .q43
  | .q45 => .q52
  | .q46 => .q41
  | .q47 => .q44
  | .q48 => .q34
  | .q49 => .q15
  | .q50 => .q27
  | .q51 => .q54
  | .q52 => .q15
  | .q53 => .q55
  | .q54 => .q56
  | .q55 => .q57
  | .q56 => .q16
  | .q57 => .q16
  | .q58 => .q42



def dfaStep1 : Q59 → Q59
  | .q0 => .q11
  | .q1 => .q11
  | .q2 => .q11
  | .q3 => .q11
  | .q4 => .q11
  | .q5 => .q11
  | .q6 => .q18
  | .q7 => .q20
  | .q8 => .q22
  | .q9 => .q20
  | .q10 => .q20
  | .q11 => .q11
  | .q12 => .q20
  | .q13 => .q20
  | .q14 => .q25
  | .q15 => .q22
  | .q16 => .q26
  | .q17 => .q28
  | .q18 => .q11
  | .q19 => .q30
  | .q20 => .q11
  | .q21 => .q32
  | .q22 => .q11
  | .q23 => .q25
  | .q24 => .q20
  | .q25 => .q11
  | .q26 => .q11
  | .q27 => .q32
  | .q28 => .q40
  | .q29 => .q20
  | .q30 => .q22
  | .q31 => .q11
  | .q32 => .q40
  | .q33 => .q11
  | .q34 => .q32
  | .q35 => .q22
  | .q36 => .q11
  | .q37 => .q11
  | .q38 => .q40
  | .q39 => .q18
  | .q40 => .q11
  | .q41 => .q32
  | .q42 => .q22
  | .q43 => .q51
  | .q44 => .q51
  | .q45 => .q40
  | .q46 => .q53
  | .q47 => .q51
  | .q48 => .q20
  | .q49 => .q40
  | .q50 => .q18
  | .q51 => .q11
  | .q52 => .q18
  | .q53 => .q11
  | .q54 => .q20
  | .q55 => .q20
  | .q56 => .q58
  | .q57 => .q32
  | .q58 => .q40



def dfaAcc : Q59 → Bool
  | .q0 | .q6 | .q8 | .q10 | .q17 | .q21 | .q24 | .q27 | .q28 => true
  | .q30 | .q32 | .q35 | .q38 | .q39 | .q42 | .q50 | .q58 => true
  | _ => false



def dfaRun : Q59 → List Bool → Q59
  | q, [] => q
  | q, false :: rest => dfaRun (dfaStep0 q) rest
  | q, true :: rest => dfaRun (dfaStep1 q) rest



def dfaSubList : Q59 → List Q59
  | .q0 => []
  | .q1 => [.q51, .q53]
  | .q2 => [.q10]
  | .q3 => [.q12]
  | .q4 => [.q13, .q15, .q16]
  | .q5 => [.q14]
  | .q6 => []
  | .q7 => []
  | .q8 => [.q6, .q39]
  | .q9 => []
  | .q10 => []
  | .q11 => []
  | .q12 => [.q6, .q7, .q8, .q9, .q54, .q55]
  | .q13 => [.q24]
  | .q14 => [.q17, .q19, .q21, .q23, .q56, .q57]
  | .q15 => [.q21, .q27, .q28, .q35, .q38, .q39, .q45, .q52]
  | .q16 => [.q27, .q34, .q45, .q49]
  | .q17 => []
  | .q18 => [.q28, .q32, .q36, .q40]
  | .q19 => []
  | .q20 => [.q18, .q22, .q25, .q33, .q53]
  | .q21 => [.q17]
  | .q22 => [.q9, .q18, .q32, .q37, .q40]
  | .q23 => []
  | .q24 => []
  | .q25 => [.q28, .q30, .q32, .q58]
  | .q26 => [.q32, .q40]
  | .q27 => []
  | .q28 => []
  | .q29 => [.q8, .q39, .q46, .q48]
  | .q30 => []
  | .q31 => [.q6, .q8, .q29, .q33, .q36, .q44, .q55]
  | .q32 => [.q28]
  | .q33 => [.q8, .q23, .q29, .q47, .q48]
  | .q34 => [.q21]
  | .q35 => [.q8, .q21, .q27, .q30, .q38, .q39, .q42, .q50]
  | .q36 => [.q6, .q8, .q39, .q42]
  | .q37 => [.q8, .q48]
  | .q38 => [.q28, .q32, .q58]
  | .q39 => [.q6]
  | .q40 => [.q9, .q32]
  | .q41 => [.q21, .q27, .q34]
  | .q42 => [.q6, .q8]
  | .q43 => [.q17, .q21, .q27, .q38, .q41, .q44, .q45, .q46, .q49, .q52, .q57]
  | .q44 => [.q21, .q27, .q34, .q41, .q45]
  | .q45 => [.q27, .q28]
  | .q46 => [.q17, .q21, .q50]
  | .q47 => [.q21, .q34]
  | .q48 => [.q8, .q23]
  | .q49 => [.q27, .q38, .q45]
  | .q50 => [.q17, .q21]
  | .q51 => [.q18, .q28, .q32, .q40, .q53]
  | .q52 => [.q38, .q39]
  | .q53 => [.q18, .q28, .q32]
  | .q54 => [.q8, .q29, .q39, .q48, .q55]
  | .q55 => [.q8, .q29, .q39]
  | .q56 => [.q21, .q34, .q41, .q57]
  | .q57 => [.q21, .q41]
  | .q58 => [.q32]



def dfaSubBool (u v : Q59) : Bool :=
  (u == v) || (u == .q11) || (dfaSubList u).contains v


def rClassA : List Bool → Q59
  | [] => .q0
  | true :: _ => .q1
  | [false] => .q2
  | false :: true :: _ => .q3
  | false :: false :: true :: _ => .q5
  | false :: false :: _ => .q4



def rClassC : List Bool → Option Q59
  | [true] => some .q0
  | true :: false :: true :: _ => some .q6
  | [true, false, false] => some .q7
  | true :: false :: false :: true :: _ => some .q8
  | true :: false :: false :: false :: _ => some .q9
  | _ => none


abbrev SegState := SegMode × ℕ × List Bool × List Bool


def modeOf (s : SegState) : SegMode := s.1



def s₀ : SegState := (.mC, 0, [], [true])


def stepALoop (Ls : List Bool) : List Bool → SegState
  | [] => (.mC, 0, Ls, [true])
  | false :: Rs' => stepALoop (false :: Ls) Rs'
  | [true] => (.mC, 0, Ls.tail, [true, false, false])
  | true :: true :: Rs' => (.mC, 0, Ls.tail, true :: false :: false :: false :: Rs')
  | [true, false] => (.mC, 0, Ls.tail, [true, false, false, true, false, true])
  | true :: false :: true :: Rs' => (.mA, 0, false :: true :: false :: false :: true :: Ls, Rs')
  | true :: false :: false :: Rs' => (.mC, 0, Ls.tail, true :: false :: true :: Rs')


def turnC1 (l Rs : List Bool) : Option SegState :=
  match Rs with
  | [true] => some (.mA, 0, false :: true :: false :: l, [])
  | true :: false :: true :: Rt => some (.mA, 1, false :: true :: false :: l, true :: Rt)
  | [true, false, false] => some (.mA, 2, false :: true :: false :: l, [])
  | true :: false :: false :: true :: Rt => some (.mA, 2, false :: true :: false :: l, true :: Rt)
  | true :: false :: false :: false :: Rt => some (.mA, 3, false :: true :: false :: l, Rt)
  | _ => none



def stepC000 (l Rs : List Bool) : Option SegState :=
  match Rs with
  | [true] => some (.mC, 0, false :: true :: l, [true, false, false])
  | true :: false :: true :: Rt =>
    some (.mA, 0, false :: true :: false :: false :: true :: false :: false :: true :: l, Rt)
  | true :: false :: false :: Rt => some (.mC, 0, false :: true :: l, true :: false :: true :: Rt)
  | _ => none



def stepC (Ls Rs : List Bool) : Option SegState :=
  match Ls with
  | true :: l => turnC1 l Rs
  | [] | [false] | [false, false] => stepC000 [] Rs
  | false :: false :: false :: l => stepC000 l Rs
  | [false, false, true] => some (.mC, 0, [], true :: false :: false :: Rs)
  | false :: false :: true :: false :: l => some (.mC, 0, l, true :: false :: false :: Rs)
  | false :: false :: true :: true :: _ => none
  | [false, true] => some (.mC, 0, [], true :: false :: Rs)
  | false :: true :: false :: l => some (.mC, 0, l, true :: false :: Rs)
  | false :: true :: true :: l =>
    match Rs with
    | true :: r => some (.mC, 0, l, true :: false :: false :: false :: r)
    | _ => none


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mA => some (stepALoop (zeroRuns s.2.1 s.2.2.1) s.2.2.2)
  | .mC => stepC s.2.2.1 s.2.2.2



partial def loop (s : SegState) (i : Nat) (deadline lastRep : Nat) : IO Unit := do
  if i % 65536 == 0 then
    let now ← IO.monoMsNow
    if now ≥ deadline then
      IO.println s!"END {i} {(reprStr s).length}"
      return
    if now ≥ lastRep + 60000 then
      IO.println s!"PROG {i} {(reprStr s).length}"
      (← IO.getStdout).flush
      match stepMacro s with
      | none => IO.println s!"HALT {i}"
      | some s' => loop s' (i+1) deadline now
      return
  match stepMacro s with
  | none => IO.println s!"HALT {i} {(reprStr s).length}"
  | some s' => loop s' (i+1) deadline lastRep

def main (args : List String) : IO Unit := do
  let secs := (args.headD "60").toNat!
  let now ← IO.monoMsNow
  loop s₀ 0 (now + secs*1000) now
