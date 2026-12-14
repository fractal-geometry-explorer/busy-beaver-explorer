"""Write lean/WalkSteps.lean: every proved step of the walk (lean/Steps_*.lean) as a partial function on
(suffix, header, digits, length and value of V), with its soundness lemma, and the whole walk W as their iteration.

usage: python3 gen_walk.py > ../lean/WalkSteps.lean   (reads the step statements with parse_steps.py)
"""
import json, os, sys, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import parse_steps as PS

T = PS.table(os.environ.get('STEPS_DIR', os.path.join(HERE, '..', 'lean')))

def lean_bits(bs): return '[' + ', '.join('true' if b else 'false' for b in bs) + ']'

HEAD = r'''import Steps_1001h5
import Steps_1001h7
import Steps_11h7
import Steps_1h5
import Steps_001h7
import Steps_0001h5
import Steps_0001h7
import Steps_start

/-!
# The whole walk of the rebuild, as one function

Written by `py/gen_walk.py` from the statements of the step theorems in `Steps_*.lean`; do not edit.
Each step theorem becomes a partial function `f_<name>` on (suffix S, header h, unread digits X, length and value
of the down-counter): it applies when the suffix and header are its own and X starts with its digit pattern, and
returns the next (suffix, header, digits, length, value).  `f_<name>_ok` proves that the machine goes from the
clean configuration `ccfg S h X Ltop v R0` to the one it returns, for every down-counter v of that length and value.
A suffix starting with 0 is a tick (`tick_step`).  `W` iterates these until the suffix is empty; `W_ok` is the
induction that composes them.
-/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace H49767
open TM

local notation "rf" => List.replicate

def hdr : Bool → List Bool
  | false => hdr0
  | true => hdr1

/-- The clean configuration: suffix S above the gap `00`, the unread digits X of the up-counter above it. -/
def ccfg (S : List Bool) (h : Bool) (X : List Bool) (Ltop : Tape) (v : List Bool) (R0 : Tape) : Config :=
  ⟨cons false (cons false (app S (encU X Ltop))), app (hdr h) (encV v R0), .D⟩

/-- The leading run of b: its length and the rest. -/
def lead (b : Bool) : List Bool → Nat × List Bool
  | [] => (0, [])
  | x :: xs => if x = b then ((lead b xs).1 + 1, (lead b xs).2) else (0, x :: xs)

theorem lead_spec (b : Bool) : ∀ X : List Bool, X = rf (lead b X).1 b ++ (lead b X).2
  | [] => rfl
  | x :: xs => by
    unfold lead
    by_cases hx : x = b
    · simp only [hx, ite_true, List.replicate_succ, List.cons_append]; exact congrArg _ (lead_spec b xs)
    · simp [hx]

def stripL : List Bool → List Bool → Option (List Bool)
  | [], X => some X
  | a :: L, b :: X => if a = b then stripL L X else none
  | _ :: _, [] => none

theorem stripL_ok : ∀ (L X Y : List Bool), stripL L X = some Y → X = L ++ Y
  | [], X, Y, h => by simp [stripL] at h; simp [h]
  | a :: L, b :: X, Y, h => by
    unfold stripL at h
    by_cases hab : a = b
    · subst hab; simp only [ite_true] at h; rw [stripL_ok L X Y h]; rfl
    · simp [hab] at h
  | _ :: _, [], Y, h => by simp [stripL] at h

/-- X = rf (2 r + a) b ++ (L ++ Y): returns (r, Y). -/
def matchRun (b : Bool) (a : Nat) (L X : List Bool) : Option (Nat × List Bool) :=
  if a ≤ (lead b X).1 ∧ ((lead b X).1 - a) % 2 = 0 then
    match stripL L (lead b X).2 with
    | some Y => some (((lead b X).1 - a) / 2, Y)
    | none => none
  else none

theorem matchRun_ok (b : Bool) (a : Nat) (L X : List Bool) (r : Nat) (Y : List Bool)
    (h : matchRun b a L X = some (r, Y)) : X = rf (2 * r + a) b ++ (L ++ Y) := by
  unfold matchRun at h
  split at h
  · rename_i hc
    split at h
    · rename_i Y' hY
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e := stripL_ok L _ _ hY
      have e2 : 2 * (((lead b X).1 - a) / 2) + a = (lead b X).1 := by omega
      rw [e2, ← e]; exact lead_spec b X
    · cases h
  · cases h

/-- Y = rf (s + 1) true ++ ([false] ++ Z): returns (s, Z). -/
def matchC (Y : List Bool) : Option (Nat × List Bool) :=
  match (lead true Y).1, (lead true Y).2 with
  | t + 1, false :: Z => some (t, Z)
  | _, _ => none

theorem matchC_ok (Y : List Bool) (s : Nat) (Z : List Bool) (h : matchC Y = some (s, Z)) :
    Y = rf (s + 1) true ++ ([false] ++ Z) := by
  unfold matchC at h
  have e := lead_spec true Y
  split at h
  · rename_i t Z' h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h1, h2] at e; exact e
  · cases h

theorem split_low1 (v : List Bool) (h : 1 ≤ v.length) (b : Bool) (hb : val v % 2 = (if b then 1 else 0)) :
    ∃ v', v = [b] ++ v' ∧ v'.length + 1 = v.length ∧ val v' = val v / 2 := by
  cases v with
  | nil => simp at h
  | cons x v' =>
    have hx : x = b := by
      cases x <;> cases b <;> simp [val] at hb ⊢ <;> omega
    subst hx
    refine ⟨v', rfl, rfl, ?_⟩
    cases x <;> simp [val] <;> omega

/-- the result of one step: (suffix, header, unread digits, length of V, value of V) -/
abbrev Out := List Bool × Bool × List Bool × Nat × Nat

def Sound (f : List Bool → Bool → List Bool → Nat → Nat → Option Out) : Prop :=
  ∀ S h X lv vv o, f S h X lv vv = some o → ∀ (v : List Bool), v.length = lv → val v = vv → ∀ (Ltop R0 : Tape),
    ∃ z : List Bool, z.length = o.2.2.2.1 ∧ val z = o.2.2.2.2 ∧
      Reach (ccfg S h X Ltop v R0) (ccfg o.1 o.2.1 o.2.2.1 Ltop z R0)

/-- A tick: a suffix starting with 0 gets a 1 there, V goes down by one. -/
def f_tick (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  match S with
  | false :: S0 => if 1 ≤ vv then some (true :: S0, h, X, lv, vv - 1) else none
  | _ => none

theorem hdr_or (h : Bool) : hdr h = hdr0 ∨ hdr h = hdr1 := by cases h <;> simp [hdr]

theorem f_tick_ok : Sound f_tick := by
  intro S h X lv vv o H v hl hv Ltop R0
  unfold f_tick at H
  split at H
  · rename_i S0
    split at H
    · rename_i h1
      simp only [Option.some.injEq] at H; subst H; subst hl; subst hv
      obtain ⟨z, hzl, hzv, hR⟩ := tick_step (hdr h) (hdr_or h) S0 (encU X Ltop) v R0 h1
      exact ⟨z, hzl, by simp; omega, hR⟩
    · cases H
  · cases H
'''

def fam(t):
    nm = t['name'][len('step_'):]
    S0 = lean_bits(t['suf0']); h0 = 'true' if t['h0'] else 'false'
    S1 = lean_bits(t['suf1']); h1 = 'true' if t['h1'] else 'false'
    U = t['U0']; has_r = any(a['r'] for _, a in U); has_s = t['rest'] == 'c'
    if has_r:
        b, a = U[0]; L = [x for x, _ in U[1:]]
        assert a['r'] == 2 and all(aa['r'] == 0 and aa['c'] == 1 for _, aa in U[1:])
        m = f"matchRun {'true' if b else 'false'} {a['c']} {lean_bits(L)} X"
        pat = ('r', 'Y')
    else:
        L = [x for x, aa in U for _ in range(aa['c'])]
        m = f"stripL {lean_bits(L)} X"
        pat = 'Y'
    V0 = t['raw_V0']
    split = V0 != 'v0'
    bit = V0.startswith('[true]')
    Q = '2 ^ (2 * r)' if has_r else '1'
    blk = t['raw_V1'][:-len(' ++ z')]
    blk = f"({blk})"
    v0e, l0e = ('(vv / 2)', '(lv - 1)') if split else ('vv', 'lv')
    newv = f"({t['A']} * {v0e} + {t['A0']} * {Q} + {t['c0']} - ({t['A1']} * {Q} + {t['a1']}))"
    if t['bound'] is None: bnd = 'True'
    elif t['bound'][0] == 'pow': bnd = f"2 ^ (2 * r + {t['bound'][1]}) ≤ {v0e}"
    else: bnd = f"{t['bound'][1]} ≤ {v0e}"
    cond = [bnd]
    if split: cond = [f"{v0e[1:-1].replace(' / 2','')} % 2 = {1 if bit else 0}".replace('vv % 2', 'vv % 2'), '1 ≤ lv'] + cond
    cond = ' ∧ '.join(cond)
    Xn = 'Y'
    lines = []
    lines.append(f"def f_{nm} (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=")
    lines.append(f"  if S = {S0} ∧ h = {h0} then")
    mpat = '(r, Y)' if has_r else 'Y'
    lines.append(f"    match {m} with")
    lines.append(f"    | some {mpat} =>")
    ind = '      '
    if has_s:
        lines.append(f"      match matchC Y with")
        lines.append(f"      | some (s, Z) =>")
        ind = '        '
        Xn = '(rf s false ++ [true] ++ Z)'
    lines.append(f"{ind}if {cond} then some ({S1}, {h1}, {Xn}, {blk}.length + ({l0e} + {t['dlen']}), val {blk} + 2 ^ {blk}.length * {newv})")
    lines.append(f"{ind}else none")
    if has_s: lines.append(f"      | none => none")
    lines.append(f"    | none => none")
    lines.append(f"  else none")
    lines.append("")
    # proof
    args = []
    if has_r: args.append('r')
    if has_s: args.append('s')
    lines.append(f"theorem f_{nm}_ok : Sound f_{nm} := by")
    lines.append(f"  intro S h X lv vv o H v hl hv Ltop R0")
    lines.append(f"  unfold f_{nm} at H")
    lines.append(f"  split at H")
    lines.append(f"  · rename_i hS")
    lines.append(f"    obtain ⟨rfl, rfl⟩ := hS")
    lines.append(f"    split at H")
    lines.append(f"    · rename_i {'r Y' if has_r else 'Y'} hm")
    if has_r: lines.append(f"      have hX := matchRun_ok _ _ _ _ _ _ hm")
    else: lines.append(f"      have hX := stripL_ok _ _ _ hm")
    lines.append(f"      subst hX")
    ind = '      '
    if has_s:
        lines.append(f"      split at H")
        lines.append(f"      · rename_i s Z hc")
        lines.append(f"        have hY := matchC_ok _ _ _ hc")
        lines.append(f"        subst hY")
        ind = '        '
    lines.append(f"{ind}split at H")
    lines.append(f"{ind}· rename_i hc")
    lines.append(f"{ind}  simp only [Option.some.injEq] at H; subst H; subst hl; subst hv")
    i2 = ind + '  '
    if split:
        lines.append(f"{i2}obtain ⟨v', rfl, hl', hv'⟩ := split_low1 v hc.2.1 {'true' if bit else 'false'} (by simpa using hc.1)")
        vname = "v'"
        hb = "(by rw [hv']; exact hc.2.2)" if t['bound'] else ''
    else:
        vname = 'v'
        hb = "hc" if t['bound'] else ''
    lines.append(f"{i2}obtain ⟨z, hzl, hzv, hR⟩ := step_{nm} {' '.join(args)} {'Z' if has_s else 'Y'} Ltop {vname} R0 {hb}")
    lines.append(f"{i2}refine ⟨{blk} ++ z, ?_, ?_, ?_⟩")
    if split:
        lines.append(f"{i2}· simp only [List.length_append] at hl' ⊢; omega")
        lines.append(f"{i2}· rw [val_append, ← hv']; congr 2")
    else:
        lines.append(f"{i2}· simp only [List.length_append]; omega")
        lines.append(f"{i2}· rw [val_append]; congr 2")
    if has_r:
        lines.append(f"{i2}  all_goals generalize 2 ^ (2 * r) = Q at *")
    lines.append(f"{i2}  all_goals omega")
    lines.append(f"{i2}· simpa only [ccfg, hdr, List.append_assoc] using hR")
    lines.append(f"{ind}· cases H")
    if has_s:
        lines.append(f"      · cases H")
    lines.append(f"    · cases H")
    lines.append(f"  · cases H")
    lines.append("")
    return nm, "\n".join(lines)

TAIL = r'''
/-- every step, the tick first -/
def fams : List (List Bool → Bool → List Bool → Nat → Nat → Option Out) := [f_tick, FAMS]

theorem fams_sound : ∀ f ∈ fams, Sound f := by
  intro f hf
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with OKS

def stepW (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) : Option Out :=
  fams.findSome? (fun f => f S h X lv vv)

theorem stepW_ok : Sound stepW := by
  intro S h X lv vv o H
  obtain ⟨f, hf, he⟩ := List.exists_of_findSome?_eq_some H
  exact fams_sound f hf S h X lv vv o he

/-- The walk: steps until the suffix is empty.  Result: (header, unread digits, length of V, value of V). -/
def W : Nat → List Bool → Bool → List Bool → Nat → Nat → Option (Bool × List Bool × Nat × Nat)
  | 0, _, _, _, _, _ => none
  | _ + 1, [], h, X, lv, vv => some (h, X, lv, vv)
  | fuel + 1, b :: S, h, X, lv, vv =>
    match stepW (b :: S) h X lv vv with
    | some o => W fuel o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2
    | none => none

theorem W_ok : ∀ (fuel : Nat) (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) (h' : Bool) (X' : List Bool)
    (lv' vv' : Nat), W fuel S h X lv vv = some (h', X', lv', vv') →
    ∀ (v : List Bool), v.length = lv → val v = vv → ∀ (Ltop R0 : Tape),
      ∃ z : List Bool, z.length = lv' ∧ val z = vv' ∧ Reach (ccfg S h X Ltop v R0) (ccfg [] h' X' Ltop z R0)
  | 0, _, _, _, _, _, _, _, _, _, H => by simp [W] at H
  | fuel + 1, [], h, X, lv, vv, h', X', lv', vv', H => by
    intro v hl hv Ltop R0
    simp only [W, Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl, rfl, rfl⟩ := H
    exact ⟨v, hl, hv, ⟨0, rfl⟩⟩
  | fuel + 1, b :: S, h, X, lv, vv, h', X', lv', vv', H => by
    intro v hl hv Ltop R0
    simp only [W] at H
    split at H
    · rename_i o ho
      obtain ⟨z1, hl1, hv1, hR1⟩ := stepW_ok _ _ _ _ _ o ho v hl hv Ltop R0
      obtain ⟨z2, hl2, hv2, hR2⟩ := W_ok fuel _ _ _ _ _ h' X' lv' vv' H z1 hl1 hv1 Ltop R0
      exact ⟨z2, hl2, hv2, hR1.trans hR2⟩
    · cases H

end H49767
'''

out = [HEAD]
names = []
for t in T:
    nm, txt = fam(t)
    names.append(nm); out.append(txt)
tail = TAIL.replace('FAMS', ', '.join('f_' + n for n in names))
k = len(names) + 1
oks = ' | '.join(['rfl'] * k)
cases = '\n'.join(f"  · exact {x}_ok" for x in ['f_tick'] + ['f_' + n for n in names])
tail = tail.replace("  rcases hf with OKS", f"  rcases hf with {oks}\n{cases}")
out.append(tail)
print("\n".join(out))
