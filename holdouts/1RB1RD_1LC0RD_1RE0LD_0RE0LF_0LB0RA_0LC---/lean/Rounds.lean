import TM.Multiplier

/-!
# The run, round by round

A program, not a proof.  A round goes from one stack that is emptied on blank tape to the next.  `py/rounds.py` builds
it and sums up what it prints.

    rounds D run 100       (or F) for each round up to step 10^100: number, power of ten, cells left when the last push
                           other than a `d` is made, the stack (bottom first), and for each word that begins 011 the
                           cells left and the largest k for which the stack takes 2^k visits
    rounds D from 60       reads stacks (bottom first), one a line, and starts each on blank tape: `dry` if the first visit
                           empties it, `halt r` for a halt in round r, `ok` if it gets through 60 rounds
-/

open TM.Multiplier

def Tok.ch : Tok → Char | .z => 'z' | .o => 'o' | .d => 'd' | .q => 'q'

def tok (c : Char) : Tok := if c == 'z' then .z else if c == 'o' then .o else if c == 'd' then .d else .q

def fuel : Nat := 800

/-- Cells of the word up to its last 1. -/
def cells (w : List Bool) : Nat := (w.reverse.dropWhile (!·)).length

def blankw : List Bool → Bool
  | [] => true
  | b :: w => !b && blankw w

/-- One more than the largest k up to `n` for which the stack takes 2^k visits; 0 if it takes none. -/
def room (s : List Tok) : Nat → Nat
  | 0 => if (vis fuel 1 s).isSome then 1 else 0
  | n + 1 => if (vis fuel (2 ^ (n + 1)) s).isSome then n + 2 else room s n

partial def run (tw : Bool) (N : Nat) (s : State) (n r : Nat) (last : List Bool) (ev : List String) : IO Unit := do
  if N ≤ n then return
  let s : State := ⟨s.mode, s.stack, pad s.word⟩
  match next tw fuel s with
  | none => IO.println "halt"
  | some (s', c) =>
    if s.mode == .rd && blankw s.word && s'.mode == .vt then
      let st := String.ofList (s.stack.map Tok.ch).reverse
      IO.println s!"{r} {(toString n).length - 1} {cells last} {st} {String.intercalate "," ev.reverse}"
      run tw N s' (n + c) (r + 1) [] []
    else
      let three := s.word.take 3
      -- a visit that runs into the stack, or a push of a digit
      let other := s.mode != .rd || s'.mode != .rd || three == [true, false, true]
      let ev := if s.mode == .rd && three == [false, true, true] then s!"{cells s.word}:{room s.stack 700}" :: ev else ev
      run tw N s' (n + c) r (if other then s'.word else last) ev

partial def start (tw : Bool) (m : Nat) (s : State) (r k : Nat) : String :=
  if k > 4000000 then "long" else
  let s : State := ⟨s.mode, s.stack, pad s.word⟩
  match next tw fuel s with
  | none => s!"halt {r}"
  | some (s', _) =>
    if s.mode == .rd && blankw s.word && s'.mode == .vt then
      if r == m then "ok" else start tw m s' (r + 1) (k + 1)
    else start tw m s' r (k + 1)

partial def starts (tw : Bool) (m : Nat) : IO Unit := do
  let l ← (← IO.getStdin).getLine
  if l.isEmpty then return
  let st := (l.trimAscii.toString.toList.map tok).reverse
  IO.println (if (vis fuel 1 st).isNone then "dry" else start tw m ⟨.rd, st, []⟩ 0 0)
  (← IO.getStdout).flush
  starts tw m

def main : List String → IO Unit
  | [m, "run", e] => run (m == "D") (10 ^ e.toNat!) ⟨.rd, [.z], [false, true, false, true]⟩ 47 0 [] []
  | [m, "from", k] => starts (m == "D") k.toNat!
  | _ => IO.println "usage: rounds D|F run EXPONENT, or rounds D|F from ROUNDS"
