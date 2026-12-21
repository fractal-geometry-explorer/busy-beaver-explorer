
/-! ## Halts-iff map (appended in busy-beaver-explorer, not part of DeepMind's file)

The goal proof above (`has_one_sided_word_stack_reduction_tm`) proves, for this file's concrete `stepStack`,
`evalStackCfg`, guard and start state `s₀`, that every valid state either takes a macro step of at least one machine
step to another valid state, or halts within 64 steps, and that the blank tape reaches `s₀`. Hence the machine halts
from blank tape exactly when the orbit of `s₀` under `stepStack` reaches `none`.

`osws_part% thm i` is the `i`-th component (1-based) of the anonymous-constructor proof `thm` of
`HasOneSidedWordStackReduction`, read off the proof term: witnesses and conjuncts in the order of the trusted
definition (7 guard, 8 evalStackCfg, 9 stepStack, 31 step soundness, 32 halt soundness, 35 s₀, 36 validity of s₀,
38 blank-tape entry). Lean type-checks every use, so a wrong position can only make the build fail. -/

open Lean Elab Term Meta in
/-- The components of a nested `Exists.intro`/`And.intro` proof term, outermost first. -/
private meta def oswsParts (thm : Name) : MetaM (Array Expr) := do
  let ci ← getConstInfo thm
  let v ← match ci with
    | .thmInfo t => pure t.value
    | _ => throwError "{thm} is not a theorem"
  let mut e := (← instantiateMVars v)
  let mut parts : Array Expr := #[]
  repeat
    e := e.consumeMData.headBeta
    if e.isAppOfArity ``Exists.intro 4 || e.isAppOfArity ``And.intro 4 then
      parts := parts.push (e.getArg! 2); e := e.getArg! 3
    else if parts.isEmpty then
      -- a goal proof written as `witness.toHasOneSidedWordStackReduction`: unfold it once to the tuple
      match ← unfoldDefinition? e with
      | some e' => e := e'
      | none => parts := parts.push e; break
    else
      parts := parts.push e; break
  return parts

open Lean Elab Term Meta in
local elab "osws_part% " id:ident idx:num : term => do
  let parts ← oswsParts (← realizeGlobalConstNoOverloadWithInfo id)
  let i := idx.getNat - 1
  if h : i < parts.size then return parts[i] else throwError "only {parts.size} components"

open Lean Elab Command Term Meta in
local elab "#osws_show " id:ident : command => liftTermElabM do
  let parts ← oswsParts (← realizeGlobalConstNoOverloadWithInfo id)
  logInfo m!"OSWS parts={parts.size} guard=<<{parts[6]!}>> eval=<<{parts[7]!}>> step=<<{parts[8]!}>> s0=<<{parts[34]!}>>"
