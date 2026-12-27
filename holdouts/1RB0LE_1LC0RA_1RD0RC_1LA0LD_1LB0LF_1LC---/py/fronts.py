#!/usr/bin/env python3
"""Write lean/Copy.lean of 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- and of its mirror twin
1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: the six fronts that copy text into the settled zone.

A visit is followed from the inner edge of the zone (the 11 cells `foot` of lean/Zone.lean) with a front and one letter
behind it and an unknown rest.  Each time the head enters the rest with a new foot behind it, the rest is taken to send it
back with a new header (`Ret`).  The visits go on until the letter has moved to the other side of the front.
usage: python3 py/fronts.py
"""
import os

T = dict(A=((1, 1, 'B'), (0, -1, 'E')), B=((1, -1, 'C'), (0, 1, 'A')), C=((1, 1, 'D'), (0, 1, 'C')),
         D=((1, -1, 'A'), (0, -1, 'D')), E=((1, -1, 'B'), (0, -1, 'F')), F=((1, -1, 'C'), None))
HDR, FOOT = '11100100', '00010010101'                      # header from the end inward; foot nearest cell first
LETTER = {'u': '101100', 'v': '0101101'}


def S(word):
    return ''.join(LETTER.get(c, c) for c in word.replace(' ', ''))


def run(left, right, first):
    """State C at the first cell of `right`; both nearest cell first.  Runs until a cell outside is needed, or until the
    head is back at the outer edge with a new header.  Returns steps, left, right, 'rest' / 'done' / None."""
    s, l, r, n = 'C', list(left)[::-1], list(right)[::-1], 0
    while r:
        if s == 'C' and not l and not (first and n == 0) and ''.join(r[:-9:-1]) == HDR:
            return n, '', ''.join(r[::-1])[8:], 'done'
        t = T[s][int(r[-1])]
        if t is None or (t[1] < 0 and not l):
            return n, '', '', None
        r.pop()
        if t[1] > 0:
            l.append(str(t[0]))
        else:
            r += [str(t[0]), l.pop()]
        s, n = t[2], n + 1
    return n, ''.join(l[::-1]), '', 'rest' if s == 'C' else None


def visit(word):
    """One visit to `word` + rest: the pieces between two trips into the rest, and the new word."""
    left, right, pieces = FOOT, word, []
    while len(pieces) < 40:
        n, left, right, why = run(left, right, not pieces)
        if why == 'done':
            return pieces + [(n, right)], right
        if why is None or not left.startswith(FOOT):
            return None, None
        left = left[len(FOOT):]
        pieces.append((n, left))
        right = HDR
    return None, None


def follow(word, goal):
    out = []
    while word != goal:
        pieces, new = visit(word)
        assert pieces and len(out) < 12, word
        out.append((word, new, pieces))
        word = new
    return out


CARRY = {'u': '0 uv 101 v 101 v 101 u 0 uv 101', 'v': '0 uv 101 v 101 v 1010101 v 1000 u'}


def copy_visits(g, a):
    return follow(S(g) + S(a), S(a) + S(g))


def carry_visits(a, b):
    return follow(S(CARRY[a]) + S(b), S(a) + S(CARRY[b]))


B = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '')
F='1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---';S_='1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---'
l=lambda s:'['+', '.join('true' if c=='1' else 'false' for c in s)+']'
def visit_thm(K,K2,p,name):
    k=len(p)-1;ys=['y']+[f'y{i+1}' for i in range(k)]
    s=f'theorem {name} '
    if k:s+='{'+' '.join(f'n{i}' for i in range(k))+' : Nat} '
    s+='{'+' '.join(ys)+' : Tape} '+' '.join(f'(h{i} : Ret n{i} {ys[i]} {ys[i+1]})' for i in range(k))
    tot=' + '.join([str(p[0][0])]+[f'n{i} + {p[i+1][0]}' for i in range(k)])
    s+=f' :\n    Ret ({tot}) (app {l(K)} y)\n      (app {l(K2)} {ys[-1]}) := by\n  intro X\n'
    if k==0:return s+'  rfl\n'
    s+=f'  have a0 : steps {p[0][0]} (at_ (app foot X) (app {l(K)} y)) =\n      some (at_ (app foot (app {l(p[0][1])} X)) y) := rfl\n';acc='a0'
    for i in range(k):
        tgt=f'at_ (app foot (app {l(p[i+1][1])} X)) {ys[i+1]}' if i<k-1 else f'at_ X (app hdr (app {l(K2)} {ys[i+1]}))'
        s+=f'  have a{i+1} : steps {p[i+1][0]} (at_ (app {l(p[i][1])} X) (app hdr {ys[i+1]})) =\n      some ({tgt}) := rfl\n'
        acc=f'steps_seq trans (steps_seq trans ({acc}) (h{i} _)) a{i+1}'
    return s+f'  exact steps_congr trans (by omega) ({acc})\n'
def chain(vs,pre,out):
    """lemmas for the visits, and the proof term lines of the whole move"""
    seen=0;hs=[]
    for i,(K,K2,p) in enumerate(vs):
        nm=f'{pre}_{i+1}';out.append(visit_thm(K,K2,p,nm));k=len(p)-1
        arg=' '.join(f'(h {seen+j} (by decide))' for j in range(k))
        yy='' if k else f' (y := y {seen})'
        hs.append(f'zone_visit ({nm}{yy} {arg}) w'.replace(' )',')'));seen+=k
    acc=f'v1'
    for i in range(1,len(vs)):acc=f'steps_seq trans ({acc}) v{i+1}'
    return hs,acc
FR=[('A','0 u'),('B','0 u 0 u'),('C','0 uv 101'),('D','0 u 0 uv 101'),('E','0 u 0 uv 1010 uv 1010 uv 1010 u')]
body=[]
for nm,g in FR:
    pr=[]
    for a in 'uv':pr.append(chain(copy_visits(g, a),f'front{nm}_{a}',body))
    s=f'/-- The front `{g}` copies. -/\ndef front{nm} (y : Tape) : Tape := app {l(S(g))} y\n\ntheorem front{nm}_copies : Copier front{nm} := by\n  intro a w y n h\n  rw [atEnd_move]\n  cases a\n'
    for hs,acc in pr:
        s+='  · '+'\n    '.join(f'have v{i+1} := {x}' for i,x in enumerate(hs))+f'\n    exact ⟨_, {acc}⟩\n'
    body.append(s)
pr={}
for a in 'uv':
    for b in 'uv':pr[a+b]=chain(carry_visits(a,b),f'carry_{a}{b}',body)
C=CARRY
s=f'''/-- The front `0 uv 101 v 101 v ...`, in the two forms that hold a letter `u` and a letter `v`. -/
def carry : Bool → Tape → Tape
  | false, y => app {l(S(C['u']))} y
  | true, y => app {l(S(C['v']))} y

theorem carry_carries : Carrier carry := by
  intro a b w y n h
  rw [atEnd_move]
  cases a <;> cases b
'''
for k in('uu','uv','vu','vv'):
    hs,acc=pr[k];s+='  · '+'\n    '.join(f'have v{i+1} := {x}' for i,x in enumerate(hs))+f'\n    exact ⟨_, {acc}⟩\n'
body.append(s)
for m,o in((F,S_),(S_,F)):
  ns=[x.split()[1] for x in open(B+m+'/lean/Machine.lean') if x.startswith('namespace')][0]
  side='left' if m==S_ else 'right'
  t=f'''import Zone

/-!
# {m}: text is copied into the new zone, letter by letter

Written by `py/fronts.py` of the folder of {S_}, on top of `Zone.lean`
(`Ret`: the head goes into the rest and comes back with a new header).

At the inner edge of the {side} zone stands a **front**, a short fixed word.  Behind it lies a text in the letters `u` and
`v`, and then anything else.  The front takes the first letter of the text away, the same letter is added to the zone, and
the same front stands behind it (`Copier`).  So a text of any length is laid down unchanged as new zone, for any zone word
before it and anything behind it, as long as what lies behind sends the head back each time it comes: twice for each `u`,
three times for each `v` (`copies`).  Proved for the five fronts `0 u`, `0 u 0 u`, `0 uv 101`, `0 u 0 uv 101` and
`0 u 0 uv 1010 uv 1010 uv 1010 u`.  A sixth front holds one letter and gives it out when it takes the next (`Carrier`,
`carries`): it copies as well, one letter behind.

The twin {o} has the same rules in a mirror.
-/

namespace {ns}.Copy

open TM

set_option maxRecDepth 20000

/-- Letters in front of the rest let the head through, both ways. -/
theorem through {{n : Nat}} {{R R' : Tape}} (h : Ret n R R') (w : List Bool) :
    Ret (n + 102 * w.length) (zone w R) (zone w R') := by
  intro X
  obtain ⟨k, hk, h2⟩ := inward w (app [true, false, true, false, true] X) R
  rw [recut] at h2
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans h2 (h _)) (outward w X R'))

theorem zone_append (w t : List Bool) (R : Tape) : zone (w ++ t) R = zone w (zone t R) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (app (letIn a)) ih

theorem atEnd_move (a : Bool) (w : List Bool) (R : Tape) : atEnd (w ++ [a]) R = atEnd w (zone [a] R) := by
  unfold atEnd; rw [zone_append]

/-- How often the head goes to what lies behind the text while the text is copied. -/
def cost : List Bool → Nat
  | [] => 0
  | false :: t => cost t + 2
  | true :: t => cost t + 3

theorem cost_cons (a : Bool) (t : List Bool) : cost (a :: t) = cost t + cost [a] := by cases a <;> simp [cost]

/-- The front `g` moves one letter from the text behind it to the zone before it, and is the same front again. -/
def Copier (g : Tape → Tape) : Prop :=
  ∀ (a : Bool) (w : List Bool) (y : Nat → Tape) (n : Nat → Nat),
    (∀ i, i < cost [a] → Ret (n i) (y i) (y (i + 1))) →
    ∃ m, steps m (atEnd w (g (zone [a] (y 0)))) = some (atEnd (w ++ [a]) (g (y (cost [a]))))

/-- The front `C a` holds the letter `a`: it takes the next letter `b` and gives out `a`. -/
def Carrier (C : Bool → Tape → Tape) : Prop :=
  ∀ (a b : Bool) (w : List Bool) (y : Nat → Tape) (n : Nat → Nat),
    (∀ i, i < cost [b] → Ret (n i) (y i) (y (i + 1))) →
    ∃ m, steps m (atEnd w (C a (zone [b] (y 0)))) = some (atEnd (w ++ [a]) (C b (y (cost [b]))))

/-- **Copying.**  The text `t` behind the front becomes new zone, letter by letter and unchanged, for every zone word `w`,
as long as what lies behind the text (`z 0`, then `z 1`, ...) sends the head back each time. -/
theorem copies {{g : Tape → Tape}} (hg : Copier g) (t w : List Bool) (z : Nat → Tape) (n : Nat → Nat)
    (h : ∀ i, i < cost t → Ret (n i) (z i) (z (i + 1))) :
    ∃ m, steps m (atEnd w (g (zone t (z 0)))) = some (atEnd (w ++ t) (g (z (cost t)))) := by
  induction t generalizing w z n with
  | nil => exact ⟨0, by simp [cost, zone]⟩
  | cons a t ih =>
    have hc := cost_cons a t
    obtain ⟨m1, h1⟩ := hg a w (fun i => zone t (z i)) (fun i => n i + 102 * t.length)
      (fun i hi => through (h i (by omega)) t)
    obtain ⟨m2, h2⟩ := ih (w ++ [a]) (fun i => z (i + cost [a])) (fun i => n (i + cost [a]))
      (fun i hi => by
        have := h (i + cost [a]) (by omega)
        rwa [show i + cost [a] + 1 = i + 1 + cost [a] by omega] at this)
    refine ⟨m1 + m2, ?_⟩
    have e : w ++ a :: t = (w ++ [a]) ++ t := by simp
    rw [e, hc]
    simp only [Nat.zero_add] at h2
    exact steps_seq trans h1 h2

/-- **Copying, one letter behind.**  The front gives out the letter it held and then the text, up to the last letter,
which it holds at the end. -/
theorem carries {{C : Bool → Tape → Tape}} (hC : Carrier C) (t : List Bool) (a : Bool) (w : List Bool) (z : Nat → Tape)
    (n : Nat → Nat) (h : ∀ i, i < cost t → Ret (n i) (z i) (z (i + 1))) :
    ∃ m u b, a :: t = u ++ [b] ∧
      steps m (atEnd w (C a (zone t (z 0)))) = some (atEnd (w ++ u) (C b (z (cost t)))) := by
  induction t generalizing a w z n with
  | nil => exact ⟨0, [], a, rfl, by simp [cost, zone]⟩
  | cons b t ih =>
    have hc := cost_cons b t
    obtain ⟨m1, h1⟩ := hC a b w (fun i => zone t (z i)) (fun i => n i + 102 * t.length)
      (fun i hi => through (h i (by omega)) t)
    obtain ⟨m2, u, c, e, h2⟩ := ih b (w ++ [a]) (fun i => z (i + cost [b])) (fun i => n (i + cost [b]))
      (fun i hi => by
        have := h (i + cost [b]) (by omega)
        rwa [show i + cost [b] + 1 = i + 1 + cost [b] by omega] at this)
    refine ⟨m1 + m2, a :: u, c, by rw [e]; rfl, ?_⟩
    have e' : w ++ a :: u = (w ++ [a]) ++ u := by simp
    rw [e', hc]
    simp only [Nat.zero_add] at h2
    exact steps_seq trans h1 h2

/-! ## The fronts, visit by visit -/

'''+'\n'.join(body)+f'\nend {ns}.Copy\n'
  open(B+m+'/lean/Copy.lean','w').write(t)
