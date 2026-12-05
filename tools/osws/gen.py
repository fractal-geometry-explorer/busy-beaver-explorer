#!/usr/bin/env python3
"""Generate a Lean driver for one PR 68 machine: orbit dump + small-state basin screen."""
import re, sys, os
ROOT=os.environ.get('CRYPTIDS','/home/user/up/cryptids')
D=ROOT+'/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction'
def ctors(src, name):
    m = re.search(r'^inductive %s\b(.*?)deriving' % name, src, re.S | re.M)
    return re.findall(r'^\s*\|\s*([A-Za-z0-9_]+)', m.group(1), re.M)
def stack_types(src):
    m = re.findall(r'^def stepStack \(s : GuardedStackState (\w+) (\w+) (\w+)\)', src, re.M)
    return m[-1]
def s0_body(src, mode_t):
    # last definition of s₀ with this mode type
    ms = list(re.finditer(r'^(?:private )?def s₀ : GuardedStackState (\w+) \w+ \w+ :=\s*(.*?)\n(?=\S)', src, re.S | re.M))
    ms = [m for m in ms if m.group(1) == mode_t]
    return ms[-1].group(2).strip()
def gen(mdir, mode):
    name = mdir[2:]
    src = open(f'{D}/{mdir}/Proof.lean').read()
    MT, LT, RT = stack_types(src)
    modes, tl, tr = ctors(src, MT), ctors(src, LT), ctors(src, RT)
    s0 = s0_body(src, MT)
    ns = f'BusyBeaver.{mdir}'
    S = f'GuardedStackState {MT} {LT} {RT}'
    out = f'''import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.{mdir}.Proof
open BusyBeaver {ns}
namespace Drv
def lastSeg (s : String) : String := (s.splitOn ".").getLast!
def showL {{T : Type}} [Repr T] (xs : List (T × Nat)) : String :=
  ",".intercalate (xs.map fun p => lastSeg (reprStr p.1) ++ ":" ++ toString p.2)
def showS (s : {S}) : String := lastSeg (reprStr s.mode) ++ "|" ++ showL s.L ++ "|" ++ showL s.R
def s0 : {S} := {s0}
partial def orbit (s : {S}) (i n : Nat) : IO Unit := do
  IO.println s!"{{i}} {{showS s}} {{if i % 500 == 0 then toString (evalOneSidedValid guardSpec s) else \"-\"}}"
  if i ≥ n then return
  match stepStack s with
  | none => IO.println s!"HALT {{i}}"
  | some s' => orbit s' (i+1) n
def modes : List {MT} := [{", ".join("."+c for c in modes)}]
def toksL : List {LT} := [{", ".join("."+c for c in tl)}]
def toksR : List {RT} := [{", ".join("."+c for c in tr)}]
def lists {{T : Type}} (ts : List T) (maxLen maxC : Nat) : List (List (T × Nat)) := Id.run do
  let elems := ts.flatMap fun t => (List.range (maxC+1)).map fun c => (t, c)
  let mut acc : List (List (T × Nat)) := [[]]
  let mut layer : List (List (T × Nat)) := [[]]
  for _ in [0:maxLen] do
    layer := layer.flatMap fun l => elems.map fun e => e :: l
    acc := acc ++ layer
  return acc
def runFor (s : {S}) (k : Nat) : Option Nat := Id.run do
  let mut cur := s
  for i in [0:k] do
    match stepStack cur with
    | none => return some i
    | some s' => cur := s'
  return none
def basin (maxLen maxC k : Nat) : IO Unit := do
  let mut tot := 0
  let mut halts := 0
  for m in modes do
    for L in lists toksL maxLen maxC do
      for R in lists toksR maxLen maxC do
        let s : {S} := ⟨m, L, R⟩
        if evalOneSidedValid guardSpec s then
          tot := tot + 1
          match runFor s k with
          | some i => halts := halts + 1; IO.println s!"H {{i}} {{showS s}}"
          | none => pure ()
  IO.println s!"BASIN valid={{tot}} halting={{halts}} maxLen={{maxLen}} maxC={{maxC}} k={{k}}"
end Drv
'''
    if mode == 'orbit':
        out += f'#eval show IO Unit from do\n  let n := String.toNat! ((← IO.getEnv "N").getD "2000")\n  Drv.orbit Drv.s0 0 n\n'
    else:
        out += f'#eval show IO Unit from do\n  let g (v d : String) : IO Nat := do return String.toNat! ((← IO.getEnv v).getD d)\n  Drv.basin (← g "BL" "2") (← g "BC" "2") (← g "BK" "300")\n'
    return out
if __name__ == '__main__':
    mdir, mode, outp = sys.argv[1], sys.argv[2], sys.argv[3]
    open(outp, 'w').write(gen(mdir, mode))

def gen_svc(mdir):
    src = open(f'{D}/{mdir}/Proof.lean').read()
    MT, LT, RT = stack_types(src)
    modes, tl, tr = ctors(src, MT), ctors(src, LT), ctors(src, RT)
    S = f'GuardedStackState {MT} {LT} {RT}'
    base = gen(mdir, 'none').split('end Drv')[0]
    def parser(T, cs):
        arms = "\n".join(f'  | "{c}" => some .{c}' for c in cs)
        return f'def p{T} : String → Option {T}\n{arms}\n  | _ => none\n'
    out = base + parser(MT, modes) + parser(LT, tl) + parser(RT, tr) + f'''
def pList {{T : Type}} (pt : String → Option T) (s : String) : Option (List (T × Nat)) :=
  if s == "" then some [] else
  (s.splitOn ",").mapM fun e => match e.splitOn ":" with
    | [a, b] => do let t ← pt a; let n ← b.toNat?; pure (t, n)
    | _ => none
def pState (s : String) : Option ({S}) :=
  match s.splitOn "|" with
  | [m, l, r] => do pure ⟨← p{MT} m, ← pList p{LT} l, ← pList p{RT} r⟩
  | _ => none
def svc : IO Unit := do
  let inp ← IO.FS.lines ((← IO.getEnv "IN").getD "in.txt")
  let k := String.toNat! ((← IO.getEnv "K").getD "1")
  for line in inp do
    match pState line with
    | none => IO.println "PARSE"
    | some s =>
      let v := evalOneSidedValid guardSpec s
      if !v && (← IO.getEnv "ONLYVALID").isSome then IO.println "false -"; continue
      let mut cur := s
      let mut res := ""
      for i in [0:k] do
        match stepStack cur with
        | none => res := s!"HALT {{i}}"; break
        | some s' => cur := s'
      if res == "" then res := showS cur
      IO.println s!"{{v}} {{res}}"
end Drv
#eval Drv.svc
'''
    return out
if __name__ == '__main__' and sys.argv[2] == 'svc':
    open(sys.argv[3], 'w').write(gen_svc(sys.argv[1]))
