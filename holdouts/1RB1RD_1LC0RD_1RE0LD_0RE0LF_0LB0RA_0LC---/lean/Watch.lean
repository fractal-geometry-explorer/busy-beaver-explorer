import TM.Multiplier

/-!
# How close a run comes to a halt

A program, not a proof.  It follows one of the twins with `TM.Multiplier.next` for 10^E steps and prints

* how many visits emptied the stack, by the first cells of the word they started on (`Jump.lean`: a halt needs one on 011);
* every time the word began 011: the power of ten of the step, and for how many visits, as a power of two, the stack
  would have been enough at least.

    lean Watch.lean -c watch.c; lean ../../../tools/lean/TM/Multiplier.lean -c m.c; ... TM/Basic.lean -c b.c
    leanc -O3 -o watch watch.c m.c b.c; ./watch D 100      (or F; about a minute)
-/

open TM.Multiplier

/-- The largest k up to `n` for which the stack takes 2^k visits. -/
def room (s : List Tok) : Nat → Option Nat
  | 0 => if (vis 400 1 s).isSome then some 0 else none
  | n + 1 => if (vis 400 (2 ^ (n + 1)) s).isSome then some (n + 1) else room s n

partial def go (tw : Bool) (N : Nat) (s : State) (n e110 e00 e010 e011 : Nat) : IO Unit := do
  if N ≤ n then
    IO.println s!"visits that emptied the stack, on 11: {e110}, on 00: {e00}, on 010: {e010}, on 011: {e011}"
    return
  let s : State := ⟨s.mode, s.stack, pad s.word⟩
  match next tw 400 s with
  | none => IO.println "no rule fits: a halt"
  | some (s', c) =>
    let rd := s.mode == .rd
    let out := rd && s'.mode == .vt
    match s.word with
    | false :: true :: true :: _ =>
      if rd then IO.println s!"011 at 10^{(toString n).length - 1}: {s.stack.length} tokens, room for 2^{(room s.stack 400).getD 0}"
      go tw N s' (n + c) e110 e00 e010 (if out then e011 + 1 else e011)
    | true :: _ => go tw N s' (n + c) (if out then e110 + 1 else e110) e00 e010 e011
    | false :: false :: _ => go tw N s' (n + c) e110 (if out then e00 + 1 else e00) e010 e011
    | _ => go tw N s' (n + c) e110 e00 (if out then e010 + 1 else e010) e011

def main (a : List String) : IO Unit :=
  go (a[0]! == "D") (10 ^ a[1]!.toNat!) ⟨.rd, [.z], [false, true, false, true]⟩ 47 0 0 0 0
