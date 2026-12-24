"""Write lean/WalkBase.lean, lean/Walk.lean and lean/StageWide.lean of four siblings of the first table.

usage: python3 wide_port.py        (from anywhere; needs CWaveLaw.lean, and Absorb.lean for the last two machines)

StageWide.lean: every change of stage on a wide chain, with Z empty, reaches another event, for any left words of digits and
separators.  Two cases stay out: a first item too narrow, and, in the last two machines, a first item with b = 2 followed by
no phase 2 (there the head is back on the event cell, but the item has a defect: `change_absorbed` in Absorb.lean).
`change_walk.py test N MACHINE` compares the walk with direct runs."""
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from wave_port import R, SRC

A, P = '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_', '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_'
# namespace, phase 2 ends the wave, E1 = 0RE, zero digits of Q the walk reads at the start
MS = {A + '0LE---': ('H61234', False, False, 2), A + '0LB---': ('H66280', False, False, 2),
      P + '0LA---': ('H2327', True, True, 2),
      '1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---': ('H43701', True, False, 3)}

HEAD = r'''import Walk
import @IMP@

/-! # Every change of stage on a wide chain reaches an event, for @M@

Written by `py/wide_port.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

At a change of stage the C-wave (`cwave`) comes back onto the event cell in state D (phase a = 2 or 3 of the first item)
or A (a = 1).  A step later the head stands on the boundary of the left words, in a start node of the automaton of
`Walk.lean`, which leads to the next event for any left words of digits and separators up to the top.
@DOC@
Not covered: a first item whose Q is narrower than the hypotheses say, P of fewer than 3 digits, Z not empty, left words
with a junction cell, and chains with defects. -/

namespace @NS@
open TM
set_option linter.unusedSimpArgs false

/-- An event is reached after at least one step. -/
def REp (c : Config) : Prop := ∃ s c', steps (s + 1) c = some c' ∧ Ev c'

theorem REp.of {t : Nat} {c c' : Config} (h : steps t c = some c') (ne : c ≠ c') (H : RE c') : REp c := by
  obtain ⟨s, d, e, v⟩ := H
  cases t with
  | zero => exact absurd (Option.some.inj h) ne
  | succ t => exact ⟨t + s, d, by rw [show t + s + 1 = t + 1 + s by omega]; exact steps_seq trans h e, v⟩

/-- Q of the first item, all ones, in the wave: what is left begins with @NUM@ zero digits. -/
theorem q_wave {T T' : Tape} (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T'))) (b : Ph) (w m : Nat)@HW@ :
    ∃ Y X, Vis .A (rep (w + 2) [false, true, false, true] (app [false, true] (enc pd (pIn b m) T))) .E Y ∧
      cons false (cons false Y) = app [@ZEROS@] X := by
@QCASES@

/-- One zero digit more, for a first item that is wide enough. -/
theorem q_wave' {T T' : Tape} (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T'))) (b : Ph) (w m : Nat)@HW2@ :
    ∃ Y' X, Vis .A (rep (w + 2) [false, true, false, true] (app [false, true] (enc pd (pIn b m) T))) .E
      (cons false (cons true Y')) ∧ Y' = app [@ZEROS@] X := by
@QCASES2@

section
variable {T T' : Tape} (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T')))
  {us : List LU} (g : Good us) (BL : Tape)
include hT g

/-- **Phase a = 1.** -/
theorem stage_1 (b : Ph) (w m : Nat)@HW2@ :
    REp ⟨cons false (lenc BL us), cons false (inItem .one b w m T), .A⟩ := by
  obtain ⟨Y', X, hQ, e⟩ := q_wave' hT b w m@HA2@
  have h : Vis .B (inItem .one b w m T) .A (app [true, false, true, true] Y') := by
    simp only [inItem, qIn, enc_q1]
    exact item_a1 (Y := cons false (cons true (rep (w + 1) [false, true, false, true] _))) hQ
  obtain ⟨t, c⟩ := h true (cons false (lenc BL us))
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (inItem .one b w m T), .A⟩ =
      some ⟨cons true (cons false (lenc BL us)), inItem .one b w m T, .B⟩ := rfl
  refine REp.of (steps_seq trans s0 c) (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) ?_
  subst e
  exact walk_A g BL _

/-- **Phase a = 3.** -/
theorem stage_3 (b : Ph) (w m : Nat)@HW@ :
    REp ⟨cons false (lenc BL us), cons false (inItem .three b w m T), .A⟩ := by
  obtain ⟨Y, X, hQ, e⟩ := q_wave hT b w m@HA@
  have v1 : Vis .B (inItem .three b w m T) .E (app [false, true, false, true, false, true, false, true, false, true]
      (rep w [false, true, false, true] (app [false, true] (enc pd (pIn b m) T)))) := by
    simp only [inItem, qIn, enc, enc_q1, qd]
    exact item_a3_first
  have v3 := item_a3_wave hQ
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (inItem .three b w m T), .A⟩ =
      some ⟨cons true (cons false (lenc BL us)), inItem .three b w m T, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := v1 true (cons false (lenc BL us))
@BOUNCE@
  obtain ⟨t3, c3⟩ := v3 false (cons false (lenc BL us))
  refine REp.of (@CHAIN@) (fun e => by cases congrArg TM.Cfg.st e) ?_
  rw [e]
  exact walk_D3 g BL _

/-- **Phase a = 2.** -/
theorem stage_2 (b : Ph) (w m : Nat)@HW@ :
    REp ⟨cons false (lenc BL us), cons false (@ITEM2@), .A⟩ := by
  obtain ⟨Y, X, hQ, e⟩ := q_wave hT b w m@HA@
  have h : Vis .B (@ITEM2@) .D (cons false (cons false Y)) := by
@V2@
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (@ITEM2@), .A⟩ =
      some ⟨cons true (cons false (lenc BL us)), @ITEM2@, .B⟩ := rfl
  obtain ⟨t, c⟩ := h true (cons false (lenc BL us))
  refine REp.of (steps_seq trans s0 c) (fun e => by cases congrArg TM.Cfg.st e) ?_
  rw [e]
  exact walk_D2 g BL _
end

'''

FULL = r'''/-- **Every change of stage on a wide chain reaches an event**, for any left words, any number of items after the
first and any phases.  Q has `w + 2` digits (at least 3 in the first item when a = 1 and b ≥ 2) and P `m + 3`. -/
theorem stage_wide (BL : Tape) {us : List LU} (g : Good us) (xs : List WItem) (a b : Ph) (w m : Nat)
    (hw : a = .one → b = .one ∨ 1 ≤ w) :
    REp ⟨cons false (lenc BL us), cons false (inItem a b w m (chainIn xs)), .A⟩ := by
  cases a with
  | one => exact stage_1 (cwave xs) g BL b w m (hw rfl)
  | two => exact stage_2 (cwave xs) g BL b w m
  | three => exact stage_3 (cwave xs) g BL b w m

#print axioms stage_wide

end @NS@
'''

PART = r'''/-- **Every change of stage on a wide chain reaches an event**, for any left words, any number of items after the first
and any phases, except a first item with b = 2 when no later item has a phase 2 (`change_absorbed` says what happens
then).  Q has `w + 2` digits and P `m + 3`; the first item needs the width `hw`, unless a later item has a phase 2. -/
theorem stage_wide (BL : Tape) {us : List LU} (g : Good us) (x : XItem) (xs : List XItem)
    (h : hasTwo xs = true ∨ x.b ≠ .two) (hw : hasTwo xs = false → @WIDTH@ ≤ x.w) :
    REp ⟨cons false (lenc BL us), cons false (itemX x.a x.b x.w x.m (chainX xs)), .A⟩ := by
  by_cases h2 : hasTwo xs = true
  · obtain ⟨n, us', hl, _, _⟩ := linc_total _ us g rfl
    obtain ⟨t, c⟩ := change_absorbed_event BL hl (z := []) rfl x xs h2
    exact ⟨t, _, c, _, _, _, _, _, _, rfl⟩
  · have h3 : hasTwo xs = false := by simpa using h2
    have hT := wave_noTwo xs h3
    have hb := h.resolve_left h2
    have hw := hw h3
    obtain ⟨a, b, w, m⟩ := x
    simp only at hb hw ⊢
    cases b with
    | two => exact absurd rfl hb
    | one => cases a with
      | one => exact stage_1 hT g BL .one w m (by first | exact Or.inl rfl | omega)
      | two => exact stage_2 hT g BL .one w m@OM@
      | three => exact stage_3 hT g BL .one w m@OM@
    | three => cases a with
      | one => exact stage_1 hT g BL .three w m (by first | exact Or.inr hw | omega)
      | two => exact stage_2 hT g BL .three w m@OM@
      | three => exact stage_3 hT g BL .three w m@OM@

#print axioms stage_wide

end @NS@
'''

BOUNCE_RE = '''  have s1 : steps 1 ⟨cons false (lenc BL us), cons true (app [false, true, false, true, false, true, false, true, false, true]
      (rep w [false, true, false, true] (app [false, true] (enc pd (pIn b m) T)))), .E⟩ = some ⟨cons false (cons false (lenc BL us)), _, .E⟩ := rfl
  have v2 : Vis .E (app [false, true, false, true, false, true, false, true, false, true]
      (rep w [false, true, false, true] (app [false, true] (enc pd (pIn b m) T)))) .C _ := v_E_01_none
  obtain ⟨t2, c2⟩ := v2 false (cons false (lenc BL us))
  have s2 : steps 1 ⟨cons false (lenc BL us), cons false (app [false, true, false, true, false, true, false, true, false, true]
      (rep w [false, true, false, true] (app [false, true] (enc pd (pIn b m) T)))), .C⟩ = some ⟨cons false (cons false (lenc BL us)), _, .A⟩ := rfl'''
BOUNCE_RA = '''  have s1 : steps 1 ⟨cons false (lenc BL us), cons true (app [false, true, false, true, false, true, false, true, false, true]
      (rep w [false, true, false, true] (app [false, true] (enc pd (pIn b m) T)))), .E⟩ = some ⟨cons false (cons false (lenc BL us)), _, .A⟩ := rfl'''


BACK = r'''
/-- An event reached from state C on a 0 is reached from the configuration one step later. -/
theorem RE.back {L R : Tape} (H : RE ⟨L, cons false R, .C⟩) : RE ⟨cons false L, R, .A⟩ := by
  obtain ⟨t, d, e, v⟩ := H
  cases t with
  | zero =>
    cases Option.some.inj e
    obtain ⟨_, _, _, _, _, _, h⟩ := v
    cases congrArg TM.Cfg.st h
  | succ t => exact ⟨t, d, e, v⟩
'''

BLOCK = r'''
/-- The digits before the first separator or the top. -/
def blk : List LU → Nat
  | .d0 :: r => blk r + 1
  | .d1 :: r => blk r + 1
  | .d2 :: r => blk r + 1
  | _ => 0

/-- Zero digits up to the top. -/
inductive Zeros : List LU → Prop where
  | top (r : List LU) : Zeros (.top :: r)
  | d0 {r : List LU} : Zeros r → Zeros (.d0 :: r)

/-- An increment keeps the length of the first block of digits, or leaves zero digits only. -/
theorem linc_blk (us : List LU) : Good us →
    ∃ m v, linc m us = some v ∧ Good v ∧ seps v = seps us ∧ (blk v = blk us ∨ Zeros v) := by
  induction us with
  | nil => intro g; exact absurd g id
  | cons u r ihr =>
    intro g
    cases u with
    | d0 => exact ⟨1, _, rfl, g, rfl, Or.inl rfl⟩
    | d1 => exact ⟨1, _, rfl, g, rfl, Or.inl rfl⟩
    | top => exact ⟨1, _, rfl, trivial, rfl, Or.inr (.d0 (.top _))⟩
    | rest => exact absurd g id
    | d2 =>
      obtain ⟨m, v, h, gv, sv, b⟩ := ihr g
      exact ⟨m + 1, .d0 :: v, by simp [linc, h], gv, sv, b.imp (fun b => congrArg (· + 1) b) .d0⟩
    | sep =>
      obtain ⟨m, v, h, gv, sv⟩ := linc_total _ (.sep :: r) g rfl
      refine ⟨m, v, h, gv, sv, Or.inl ?_⟩
      cases m with
      | zero => simp [linc] at h
      | succ m =>
        cases e : linc m r with
        | none => simp [linc, e] at h
        | some a =>
          cases e2 : linc m a with
          | none => simp [linc, e, e2] at h
          | some b => simp only [linc, e, e2] at h; cases h; rfl
'''


def cases(three_zeros, part, more):
    """one zero digit after another: the shape lemmas give rep (w + 3) (b = 1) or rep (w + 2) zeros (b = 2, 3)"""
    n = 3 if three_zeros else 2
    o = ['  cases b with']
    for b in ('one', 'three') if part else ('one', 'two', 'three'):
        have = 3 if b == 'one' else 2
        need = n + (1 if more else 0)
        k = need - have                       # digits of w that must exist
        q = {'one': 'qwave1 hT (w + 1) (m + 2)', 'two': "qwave2' hT w (m + 1)", 'three': "qwave3' hT w m"}[b]
        sh = {'one': "shD1 w m T'", 'two': "shD2 w (m + 1) T'"}.get(b, "SH3 w m T'")
        o.append('  | %s =>' % b)
        if k > 0:
            pat = 'w' + ''.join(' + 1' for _ in range(k))
            sub = '(w + %d)' % k
            q, sh = q.replace('(w + 1)', '(w + %d)' % (k + 1)).replace('hT w ', 'hT %s ' % sub), sh.replace(' w ', ' %s ' % sub)
            o.append('    obtain ⟨w, rfl⟩ : ∃ v, w = v + %d := ⟨w - %d, by %s⟩' % (k, k, 'omega' if three_zeros else 'cases hw with | inl h => cases h | inr h => omega'))
        o.append('    have e := ' + sh)
        o.append('    have h := ' + q)
        o.append('    simp only [pIn, enc, enc_p1, pd] at h ⊢')
        if more:
            rest = {'one': 'app [false, true, true, false] (rep (m + 2)', 'two': 'app [false, true, true, false, true, false, true, false] (rep (m + 2)',
                    'three': 'app [false, true, true, false, false, false, true, false, true, false, true, false] (rep (m + 1)'}[b]
            o.append("    refine ⟨_, rep w [false, false, false, true] (%s [false, false, true, false] T')), h, ?_⟩" % rest)
            o.append('    exact congrArg (fun t => TM.tail (TM.tail (TM.tail (TM.tail t)))) e')
        else:
            o.append('    exact ⟨_, _, h, e⟩')
    return '\n'.join(o)


def write():
    for M, (ns, part, re, nz) in MS.items():
        lean = f'{R}/{M}/lean/'
        s = open(f'{R}/{SRC}/lean/WalkBase.lean').read()
        if not re:
            s = s.replace('\nend H64715', BACK + '\nend H64715')
        if part:
            s = s.replace('\nend H64715', BLOCK + '\nend H64715')
        open(lean + 'WalkBase.lean', 'w').write(s.replace('H64715', ns))
        w = subprocess.run([sys.executable, HERE + '/change_walk.py', 'lean', ns, M], capture_output=True, text=True, check=True).stdout
        open(lean + 'Walk.lean', 'w').write(w)
        law = open(lean + 'CWaveLaw.lean').read()
        sh3 = 'shD3' if 'theorem shD3 ' in law else 'shD2'
        three = nz == 3
        hw = ' (hw : 1 ≤ w)' if three else ''
        hw2 = ' (hw : 2 ≤ w)' if three else ' (hw : b = .one ∨ 1 ≤ w)'
        item2 = 'itemX .two (ofPh b) w m T' if part else 'inItem .two b w m T'
        if part:
            args = ('v_E_00_none ' if re else '') + 'v_A_00_none v_E_01_none hQ'
            v2 = '    cases b <;> simp only [itemX, ofPh, qx, pxs, pIn, enc, enc_q1, enc_p1, qd, pd] at hQ ⊢ <;> exact w_item_a2 ' + args
        else:
            v2 = '    simp only [inItem, qIn, enc, enc_q1, qd]\n    exact item_a2 hQ'
        doc = ('An item with a phase 2 after the first one ends the wave (`Absorb.lean`); then the event is an ordinary one.'
               if part else 'This holds for every phase of every item.')
        s = HEAD + (PART if part else FULL)
        for k, v in {'IMP': 'Absorb' if part else 'CWaveLaw', 'M': M, 'DOC': doc, 'NUM': 'three' if three else 'two',
                     'HW2': hw2, 'HW': hw, 'HA2': ' hw', 'HA': ' hw' if three else '',
                     'ZEROS': ', '.join(['false, false, false, true'] * nz),
                     'QCASES2': cases(three, part, True), 'QCASES': cases(three, part, False),
                     'BOUNCE': BOUNCE_RE if re else BOUNCE_RA,
                     'CHAIN': 'steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 ' + ('(steps_seq trans c2 (steps_seq trans s2 c3))))' if re else 'c3))'),
                     'ITEM2': item2, 'V2': v2, 'WIDTH': str(nz - 1), 'OM': ' (by omega)' if three else '', 'NS': ns}.items():
            s = s.replace('@' + k + '@', v)
        open(lean + 'StageWide.lean', 'w').write(s.replace('SH3', sh3))


if __name__ == '__main__':
    write()
