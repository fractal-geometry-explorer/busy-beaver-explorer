#!/usr/bin/env python3
"""lean/FarLink.lean: the token rules as runs of this machine with a lower bound for the number of steps.

The runs are those of lean/Link.lean (written by linkgen.py); this program reads them there and adds the bounds.
usage: python3 py/farlink.py > lean/FarLink.lean
"""
import os
import re

LINK = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'Link.lean')

HEAD = '''import Link
import Program

/-! # The steps of a round

Machine: 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---.  The runs of `Link.lean` once more, with a lower bound for the number of
steps (`P36869.TVc` in the twin's `Program.lean`), so that the program there gives lower bounds for this machine's running time
too (`still_running`).  Written by `py/farlink.py` from `Link.lean`.
-/

namespace Q83189

open TM (cons tail blank app)
open Z36869 (T)
open K83189 (steps E sq blank_pad app_blank_ext E_x_nil)
open P36869 (TVc far B flat b9)

'''
TAIL = '''
/-- **Every token rule is a run of this machine, in at least the steps that `TVc` counts.** -/
theorem sound {k c w w'} (h : TVc k c w w') : Means k c w w' := by
  induction h with
  | aL _ _ ih1 ih2 => exact aL_FA ih1 ih2
  | aO w => exact aO_FA
  | aI _ ih => exact aI_FA ih
  | aNil => exact aNil_FA
  | axO w => exact axO_FA
  | axI _ ih => exact axI_FA ih
  | axL _ _ ih1 ih2 => exact axL_FA ih1 ih2
  | a1 _ ih => exact a1_FA ih
  | axEnd _ ih => show FA _ [.x] _; unfold FA; rw [E_x_nil]; exact ih
  | hL _ ih => exact ⟨hL_FH1 ih, hL_FH2 ih⟩
  | hO w => exact ⟨hO_FH1, hO_FH2⟩
  | hI _ ih => exact ⟨hI_FH1 ih, hI_FH2 ih⟩
  | hNil => exact ⟨hNil_FH1, hNil_FH2⟩
  | oO w => exact ⟨oO_FO1, oO_FO2⟩
  | oL _ ih => exact ⟨oL_FO1 ih, oL_FO2 ih⟩
  | oI w => exact ⟨oI_FO1, oI_FO2⟩
  | oNil => exact ⟨oNil_FO1, oNil_FO2⟩

/-- After `n` steps the machine is at the start of a round with the tape `x w`. -/
def At (n : Nat) (w : List T) : Prop :=
  steps n H83189.init = some ⟨blank, app [false, false, false, true, false] (E (.x :: w)), .E⟩

theorem next {n w a c} (h : At n w) (g : TVc .A c (.x :: w) a) : ∃ m, n + c ≤ m ∧ At m a := by
  obtain ⟨m, l, hm⟩ := round_run (sound g)
  refine ⟨n + m, by omega, ?_⟩
  have h2 := hm blank
  rw [show app [false, false] blank = blank by simp only [TM.app_cons, TM.app_nil, TM.cons_false_blank]] at h2
  exact sq h h2

/-- **If the program says that `k` rounds from round 9 on take `N` steps, the machine is still running after `N` steps.** -/
theorem still_running {f k N : Nat} (h : far f k N b9 = true) : ∃ c, steps N H83189.init = some c := by
  obtain ⟨m, r, l, h⟩ := P36869.far_sound (At := At) next (n := 7834) (show At 7834 (flat b9) from K83189.round9) h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  exact TM.steps_le _ h

end Q83189
'''


def costs(block):
    """One theorem of Link.lean with the bounds added."""
    prem = len(re.findall(r'\(h\d : Means', block))
    names = iter('cd')
    block = re.sub(r'\(h(\d) : Means (\.\w+) ', lambda m: f'(h{m[1]} : Means {m[2]} {next(names)} ', block)
    total = ['1', 'c', '(c + d)'][prem]
    block = re.sub(r' : (F\w+) ', rf' : \1 {total} ', block, count=1)
    if prem:
        block = re.sub(r'^(theorem \w+) ', r'\1 {%s : Nat} ' % ' '.join('cd'[:prem]), block)
    block = re.sub(r'obtain ⟨n(\d), g', r'obtain ⟨n\1, l\1, g', block)
    block = re.sub(r'obtain ⟨⟨n(\d), (\w+)⟩, ⟨m(\d), (\w+)⟩⟩', r'obtain ⟨⟨n\1, l\1, \2⟩, ⟨m\3, k\3, \4⟩⟩', block)
    return re.sub(r'(exact|refine) ⟨([^,]*), fun L', r'\1 ⟨\2, by omega, fun L', block, count=1)


def main():
    text = open(LINK).read()
    defs = text[text.index('def FA '):text.index('/-! ## Blank tails')]
    defs = re.sub(r'def (F\w+) \(w', r'def \1 (c : Nat) (w', defs).replace('∃ n, ∀ L', '∃ n, c ≤ n ∧ ∀ L')
    defs = defs.replace('Z36869.TK → List T', 'Z36869.TK → Nat → List T')
    defs = re.sub(r"\| (\.\w+), w, w'", r"| \1, c, w, w'", defs)
    defs = re.sub(r"(F[AHO]\d?) w w'", r"\1 c w w'", defs)
    start = text.index('theorem aL_FA')
    rules = re.split(r'\n\n(?=theorem )', text[start:text.index('/-- Every token rule of the twin')].strip())
    print(HEAD + defs + '\n\n'.join(costs(r) for r in rules if r.startswith('theorem') and not r.startswith('theorem az_')
                                   and not r.startswith('theorem round_run')))
    i = text.index('theorem round_run')
    r = text[i:text.index('/-- Every token rule of the twin')].strip()
    r = r.replace('{S a : List T} (h0 : FA S a)', '{c : Nat} {S a : List T} (h0 : FA c S a)').replace('1 ≤ n ∧', 'c ≤ n ∧')
    r = r.replace('obtain ⟨n0, g0⟩', 'obtain ⟨n0, l0, g0⟩')
    print('\n/-- One round, in at least the steps of its visit of A. -/\n' + r + '\n' + TAIL, end='')


if __name__ == '__main__':
    main()
