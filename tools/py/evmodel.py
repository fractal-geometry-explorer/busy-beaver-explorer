"""Event-model generator: from a table of local rules, write the Lean block model of a local run.

An **event** `(q, t, l, Y)` is the head in state `q` on `1^l enc Y`, with a token of `t` cells on its left
(`tokL t X`: nearest cell first `1^(t-1) 0 1`, then `X`).  It lasts until the head is back on the token's first
cell, with `X` untouched.  A model is a table of three kinds of rules:

* `Ev`   a block rule: the event `(q, t, l)` ends at once in a halt or an exit `(q', l', blocks ++ Y)`;
* `Glue` one cell left of a finished event (a token of one cell, `cons true`): the same, on a `1` cell;
* `Rec`  a nested call: a few steps (the "pre" run) push a stack of tokens and glue cells, then the event
         `(q0, t0, l0, Y0)` runs on the first token of the stack, and each later entry of the stack runs on what
         the one before it left (a token entry is an event, a glue entry is one `glue` step).

From the table this module writes, for the namespace of a machine:

* the rule file (one machine lemma per `Ev`, `Glue` and `Rec` rule, proved by `tools/deepmind/dmproof.py`);
* the model file: `tokL`, `Res`, `Ok`, `bindR`, `glue`, `ev`, the `ok_*` / `pre_*` lemmas and `ev_sound`;
* a fuel skeleton: `ysz` and helpers, and `ev_total` for the events named in `TOTAL`, with one `sorry` per case
  (the outcome predicates and the case proofs are the hand-written part, see `ModelRun.lean` of
  `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`).

Before writing anything it checks the table in Python: every rule against the machine on concrete tapes, and the
whole model (a Python copy of `ev`) against a direct run on random tails, with the fuel of `TOTAL`.

usage:  python3 tools/py/evmodel.py SPEC.py [--out DIR] [--check] [--trials N]
  SPEC.py   a Python file defining MACHINE, NAMESPACE, IMPORTS, EVENTS, GLUE and optionally TOTAL, LEMMA_ORDER,
            RULES_FILE (default ModelRules.lean), MODEL_FILE (default ModelRun.lean), SIZE (a Python function
            of the tail used by the fuel expressions, default `ysz`) - see the reference spec
            holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/lean/model_spec.py
  --out     where to write (default: the spec's directory)
  --check   do not write; compare with the files there (the rule file whole, the model file from `## Events` to
            `## Termination`, and the statement of `ev_total`) and exit 1 on a difference
  Without --check the model file is written whole: the model, then the fuel skeleton (with `sorry`).
  --rules-only / --model-only   write only one of the two files
"""
import importlib.util
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))


# ---------------------------------------------------------------- the table
class Ex:
    """An exit: state `q`, ones `l` (an int, or 'l+k' from the event's `l`), new blocks before `Y` (ints or 'l'),
    or `absorb`: the first block of `Y` joins the ones (`l' = (hd Y).1 + l`, tail `(hd Y).2`)."""

    def __init__(self, q, l, blocks=(), absorb=False):
        self.q, self.l, self.blocks, self.absorb = q, l, list(blocks), absorb


def ex(q, l, blocks=(), absorb=False):
    return Ex(q, l, blocks, absorb)


class Ev:
    """A block rule of the event `(q, t, lpat)`: `lpat` an int or 'l+c'; `out` an `Ex`, or `halt=True`."""
    kind = 'ev'

    def __init__(self, name, q, t, lpat, out=None, halt=False, generic=False, doc=None):
        self.name, self.q, self.t, self.lpat, self.out, self.halt = name, q, t, lpat, out, halt
        self.generic, self.doc = generic, doc
        assert halt or out is not None


class Glue(Ev):
    """A glue rule: the head in `q` on `1^l enc Y` with one `1` cell on its left.  `generic`: the rule does not
    look past the ones (`l' = l + k`, `Y` kept), so its lemma is stated on any tape `R`."""
    kind = 'glue'

    def __init__(self, name, q, lpat, out=None, halt=False, generic=False, doc=None):
        super().__init__(name, q, 1, lpat, out, halt, generic, doc)


class Rec:
    """A nested call of the event `(q, t, l)` (`l` an int): after the pre run the left is `stack` (entries `int`
    = a token of that many cells, `'g'` = one glue cell; the first is a token) on `X`, and the head is in `q0`
    on `1^l0 enc Y` (`l0` an int) or on the first block of `Y` (`l0 = 'hd'`)."""
    kind = 'rec'

    def __init__(self, name, q, t, l, q0, l0, stack, doc=None):
        assert isinstance(l, int) and isinstance(stack[0], int)
        self.name, self.q, self.t, self.lpat, self.q0, self.l0, self.stack, self.doc = name, q, t, l, q0, l0, stack, doc
        self.halt, self.generic = False, False


def lsplit(p):
    """'l+c' -> (True, c); c -> (False, c)."""
    if isinstance(p, int):
        return False, p
    m = re.fullmatch(r'l\s*\+\s*(\d+)', p.strip())
    assert m, p
    return True, int(m.group(1))


# ---------------------------------------------------------------- Lean text
def lpat_lean(p, paren, used=True):
    var, c = lsplit(p)
    if not var:
        return str(c)
    s = ('l' if used else '_') + (' + %d' % c if c else '')
    return '(%s)' % s if paren and c else s


def lexpr_lean(x, paren=True):
    var, c = lsplit(x)
    if not var:
        return str(c)
    s = 'l + %d' % c if c else 'l'
    return '(%s)' % s if paren and c else s


def uses_l(r):
    if r.halt or r.kind == 'rec':
        return False
    o = r.out
    return lsplit(o.l)[0] or 'l' in o.blocks


def res_lean(r, paren):
    if r.halt:
        return '.halt'
    o = r.out
    if o.absorb:
        _, c = lsplit(o.l)
        s = '.ex .%s ((hd Y).1 + %d) (hd Y).2' % (o.q, c)
    else:
        Y = 'Y' if not o.blocks else '(' + ' :: '.join([str(b) for b in o.blocks] + ['Y']) + ')'
        s = '.ex .%s %s %s' % (o.q, lexpr_lean(o.l), Y)
    return '(%s)' % s if paren else s


def pfx(s):
    return 'cons true' if s == 'g' else 'tokL %d' % s


def nested(stack, X='X'):
    return pfx(stack[0]) + ' ' + (X if len(stack) == 1 else '(' + nested(stack[1:], X) + ')')


def compose(stack):
    return pfx(stack[0]) if len(stack) == 1 else 'fun X => ' + nested(stack)


def call_lean(s):
    return 'glue q l Y' if s == 'g' else 'ev n q %d l Y' % s


def cont_lean(stages):
    if len(stages) == 1:
        return 'glue' if stages[0] == 'g' else 'fun q l Y => ' + call_lean(stages[0])
    return 'fun q l Y => bindR (%s) %s' % (call_lean(stages[0]), cont_lean(stages[1:]))


def inner_lean(r):
    if r.l0 == 'hd':
        return 'ev n .%s %d (hd Y).1 (hd Y).2' % (r.q0, r.stack[0])
    return 'ev n .%s %d %d Y' % (r.q0, r.stack[0], r.l0)


def ev_arm(r):
    head = '    | .%s, %d, %s => ' % (r.q, r.t, lpat_lean(r.lpat, False, uses_l(r)))
    if r.kind == 'rec':
        if len(r.stack) == 1:
            return head + inner_lean(r)
        return head + 'bindR (%s) %s' % (inner_lean(r), cont_lean(r.stack[1:]))
    return head + ('some .halt' if r.halt else 'some %s' % res_lean(r, True))


def glue_arm(r):
    u = uses_l(r)
    return '  | .%s, %s, %s => %s' % (r.q, lpat_lean(r.lpat, False, u), 'Y' if not r.halt else '_',
                                     'some .halt' if r.halt else 'some %s' % res_lean(r, True))


def ok_args(r):
    return (['(l : Nat)'] if lsplit(r.lpat)[0] else []) + ['(Y : List Nat)']


def lemma_name(r):
    return {'ev': 'ev', 'glue': 'g', 'rec': 'glue'}[r.kind] + r.name


def ok_name(r):
    return 'ok_' + ('g' if r.kind == 'glue' else '') + r.name


def ok_lemma(r, nsteps):
    p = 'cons true' if r.kind == 'glue' else 'tokL %d' % r.t
    st = 'theorem %s %s : Ok (%s) .%s %s Y %s := ' % (ok_name(r), ' '.join(ok_args(r)), p, r.q,
                                                     lpat_lean(r.lpat, True), res_lean(r, True))
    if r.halt:
        return st + 'fun _ => ⟨%d, _, rfl, rfl⟩' % nsteps
    larg = 'l ' if lsplit(r.lpat)[0] else ''
    if r.generic:
        return st + 'fun X => ⟨_, %s X _⟩' % lemma_name(r)
    return st + 'by\n  intro X; have g := %s %sX (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩' % (lemma_name(r), larg)


def pre_lemma(r):
    tgt = 'rep (hd Y).1 [true] (enc (hd Y).2)' if r.l0 == 'hd' else 'rep %d [true] (enc Y)' % r.l0
    return ('theorem pre_%s (Y : List Nat) (X : Tape) :\n'
            '    Reach ⟨tokL %d X, rep %d [true] (enc Y), .%s⟩ ⟨%s, %s, .%s⟩ := by\n'
            '  have g := %s X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩'
            % (r.name, r.t, r.lpat, r.q, nested(r.stack), tgt, r.q0, lemma_name(r)))


def bind_proof(stack, prf0, ind):
    s = 'Ok.bind (p₁ := %s) (p₂ := %s) (%s)' % (pfx(stack[0]), compose(stack[1:]), prf0)
    rest = stack[1:]
    if len(rest) == 1:
        return s + ' ' + ('glue_ok' if rest[0] == 'g' else '(fun q l Y => ih q %d l Y)' % rest[0])
    prf = 'glue_ok q l Y' if rest[0] == 'g' else 'ih q %d l Y' % rest[0]
    return s + '\n' + ' ' * (ind + 2) + '(fun q l Y => ' + bind_proof(rest, prf, ind + 2) + ')'


def sound_case(r, okargs):
    if r.kind != 'rec':
        return '    · cases h; exact %s %s' % (ok_name(r), ' '.join('_' * 1 for _ in range(okargs)))
    if len(r.stack) == 1:
        return '    · exact Ok.pre (p\' := %s) (pre_%s Y) (ih _ _ _ _ r h)' % (compose(r.stack), r.name)
    return ('    · exact Ok.pre (p\' := %s) (pre_%s Y)\n        (%s r h)'
            % (compose(r.stack), r.name, bind_proof(r.stack, 'ih _ _ _ _', 8)))


PRELUDE = '''/-! ## Events -/

/-- A token of `t` cells, nearest cell first: `1^(t-1) 0 1`, then `X`. -/
def tokL (t : Nat) (X : Tape) : Tape := rep (t - 1) [true] (cons false (cons true X))

/-- The outcome of an event: an exit (state, ones, blocks) or a halt. -/
inductive Res where
  | ex (q : St) (l : Nat) (Y : List Nat)
  | halt

/-- The first block and the rest (an empty tail reads as an empty block). -/
def hd : List Nat → Nat × List Nat
  | [] => (0, [])
  | u :: Y => (u, Y)

theorem enc_hd (Y : List Nat) : enc Y = cons false (rep (hd Y).1 [true] (enc (hd Y).2)) := by
  cases Y with
  | nil => exact cons_false_blank.symm
  | cons u Y => rfl

/-- From `p X` on the left and the head on `1^l enc Y` in state `q`, every `X`: the outcome `r`, with `X` left. -/
def Ok (p : Tape → Tape) (q : St) (l : Nat) (Y : List Nat) : Res → Prop
  | .ex q' l' Y' => ∀ X, Reach ⟨p X, rep l [true] (enc Y), q⟩ ⟨X, rep l' [true] (enc Y'), q'⟩
  | .halt => ∀ X, Halts trans ⟨p X, rep l [true] (enc Y), q⟩

def bindR (o : Option Res) (f : St → Nat → List Nat → Option Res) : Option Res :=
  match o with
  | some (.ex q l Y) => f q l Y
  | some .halt => some .halt
  | none => none

theorem halts_of_reach {c c' : Config} (h : Reach c c') (h' : Halts trans c') : Halts trans c := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨m, d, h1, h2⟩ := h'
  exact ⟨s + m, d, steps_seq trans hs h1, h2⟩

theorem Ok.bind {p₁ p₂ : Tape → Tape} {q : St} {l : Nat} {Y : List Nat} {o : Option Res}
    {f : St → Nat → List Nat → Option Res} (h₁ : ∀ r, o = some r → Ok p₁ q l Y r)
    (h₂ : ∀ q' l' Y' r, f q' l' Y' = some r → Ok p₂ q' l' Y' r) :
    ∀ r, bindR o f = some r → Ok (fun X => p₁ (p₂ X)) q l Y r := by
  intro r h
  cases o with
  | none => cases h
  | some r₁ =>
    have o₁ := h₁ r₁ rfl
    cases r₁ with
    | halt =>
      cases h
      intro X
      exact o₁ (p₂ X)
    | ex q₁ l₁ Y₁ =>
      have o₂ := h₂ q₁ l₁ Y₁ r h
      cases r with
      | halt => intro X; exact halts_of_reach (o₁ (p₂ X)) (o₂ X)
      | ex q' l' Y' => intro X; exact reach_trans (o₁ (p₂ X)) (o₂ X)

theorem Ok.pre {p p' : Tape → Tape} {q q' : St} {l l' : Nat} {Y Y' : List Nat} {r : Res}
    (G : ∀ X, Reach ⟨p X, rep l [true] (enc Y), q⟩ ⟨p' X, rep l' [true] (enc Y'), q'⟩) (h : Ok p' q' l' Y' r) :
    Ok p q l Y r := by
  cases r with
  | halt => intro X; exact halts_of_reach (G X) (h X)
  | ex q'' l'' Y'' => intro X; exact reach_trans (G X) (h X)
'''

FUEL_HELPERS = '''/-- The size of a tail: its cells up to the last block. -/
def ysz : List Nat → Nat
  | [] => 0
  | u :: Y => u + 1 + ysz Y

theorem ysz_hd (Y : List Nat) : (hd Y).1 + ysz (hd Y).2 ≤ ysz Y := by
  cases Y with
  | nil => exact Nat.le_refl 0
  | cons u Y => show u + ysz Y ≤ u + 1 + ysz Y; omega
'''

FUEL_TOOLS = '''theorem bindR_assoc (o : Option Res) (f g : St → Nat → List Nat → Option Res) :
    bindR (bindR o f) g = bindR o (fun q l Y => bindR (f q l Y) g) := by
  rcases o with _ | _ | _ <;> rfl

theorem pos_of (l : Nat) (h : 1 ≤ l) : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
'''


def model_text(S, steps_of):
    evs, glue = S.EVENTS, S.GLUE
    out = [PRELUDE, '/-! ## The model -/\n',
           '/-- One cell left of a finished event: the head on the cell before the token. -/',
           'def glue : St → Nat → List Nat → Option Res']
    out += [glue_arm(r) for r in glue] + ['  | _, _, _ => none', '',
            '/-- The outcome of the event `(q, t, l, Y)`, with `fuel` levels of recursion; `none` if not decided. -/',
            'def ev : Nat → St → Nat → Nat → List Nat → Option Res',
            '  | 0, _, _, _, _ => none',
            '  | n + 1, q, t, l, Y =>',
            '    match q, t, l with']
    out += [ev_arm(r) for r in evs] + ['    | _, _, _ => none', '', '/-! ## Soundness -/', '',
            '/-- The tape after the first block, as the rules write it. -/',
            'abbrev rest (Y : List Nat) : Tape := rep (hd Y).1 [true] (enc (hd Y).2)', '']
    out += [ok_lemma(r, steps_of(r)) for r in glue]
    out += ['', 'theorem glue_ok : ∀ q l Y r, glue q l Y = some r → Ok (cons true) q l Y r := by',
            '  intro q l Y r h', '  unfold glue at h', '  split at h <;> cases h']
    out += ['  · exact %s %s' % (ok_name(r), ' '.join('_' for _ in ok_args(r))) for r in glue]
    out += ['', '/-! The block rules as outcomes of events. -/', '']
    out += [ok_lemma(r, steps_of(r)) for r in evs if r.kind != 'rec']
    recs = sorted((r for r in evs if r.kind == 'rec'), key=lambda r: r.name)
    if recs:
        out += ['', '/-! The first steps of the recursive rules, to the start of the inner event. -/', '']
        out += [pre_lemma(r) for r in recs]
    out += ['', 'theorem ev_sound : ∀ n q t l Y r, ev n q t l Y = some r → Ok (tokL t) q l Y r := by',
            '  intro n', '  induction n with', '  | zero => intro q t l Y r h; cases h', '  | succ n ih =>',
            '    intro q t l Y r h', '    unfold ev at h', '    split at h']
    out += [sound_case(r, len(ok_args(r))) for r in evs] + ['    · cases h']
    return '\n'.join(out) + '\n'


def total_statement(S):
    T = S.TOTAL
    lines = ['theorem ev_total : ∀ n,']
    for i, (q, t, l, fuel, outc, _ih) in enumerate(T):
        lines.append('    (∀ Y, %s ≤ n → ∃ r, ev n .%s %d %d Y = some r ∧ %s r)%s'
                     % (fuel, q, t, l, outc, ' ∧' if i + 1 < len(T) else ' := by'))
    return '\n'.join(lines)


def skeleton_text(S):
    T = S.TOTAL
    preds = sorted({re.match(r'\S+', o).group(0) for (_, _, _, _, o, _) in T})
    out = ['/-! ## Termination (skeleton written by `tools/py/evmodel.py`: fill in the outcome predicates and the '
           'cases) -/', '', FUEL_HELPERS]
    for p in preds:
        out += ['set_option linter.unusedVariables false in',
                '/-- TODO: the outcomes of the events that end in `%s`, bounded by the size `s`.' % p,
                'Seen on random tails: %s. -/' % observed_doc(p), 'def %s (s : Nat) : Res → Prop' % p, '  | .halt => True', '  | .ex _ _ _ => True  -- TODO', '']
    out += [FUEL_TOOLS, '/-- **Every event of the local run ends** (fuel = the measure). -/', total_statement(S),
            '  intro n', '  induction n with',
            '  | zero => exact ⟨%s⟩' % ', '.join('fun _ h => by omega' for _ in T),
            '  | succ n ih =>', '    obtain ⟨%s⟩ := ih' % ', '.join(ih for *_, ih in T),
            '    refine ⟨%s⟩' % ', '.join('fun Y h => ?_' for _ in T)]
    for (q, t, l, *_r) in T:
        out += ['    · -- (%s, %d, %d)' % (q, t, l), '      sorry']
    return '\n'.join(out) + '\n'


# ---------------------------------------------------------------- dmproof patterns
def tok_cells(s):
    """Nearest cell first."""
    return [1] if s == 'g' else [1] * (s - 1) + [0, 1]


def left_disp(cells):
    return ' '.join(str(c) for c in reversed(cells))


def right_in(r):
    var, c = lsplit(r.lpat)
    ones = '1 ' * c
    if r.generic:
        return ones + 'R'
    return ones + ('(1)^l ' if var else '') + '0 R'


def right_out(r):
    o = r.out
    var, c = lsplit(o.l)
    s = '1 ' * c
    if r.generic or o.absorb:
        assert not o.blocks
        return s + 'R'
    if var:
        assert not o.blocks
        return s + '(1)^l 0 R'
    for b in o.blocks:
        s += '0 ' + ('(1)^l ' if b == 'l' else '1 ' * b)
    return s + '0 R'


def lstr(x):
    var, c = lsplit(x)
    return ('l+%d' % c if c else 'l') if var else str(c)


def auto_doc(r):
    if r.doc:
        return r.doc
    key = '%s,%s' % (r.q, lstr(r.lpat)) if r.kind == 'glue' else '%s,%d,%s' % (r.q, r.t, lstr(r.lpat))
    if r.kind == 'rec':
        l0 = 'Y0' if r.l0 == 'hd' else str(r.l0)
        return '%s: to the inner event %s,%d,%s%s' % (key, r.q0, r.stack[0], l0, '' if r.l0 == 'hd' else ' on Y')
    o = r.out
    if o.absorb:
        res = '%s,%d+Y0,Y[1:]' % (o.q, lsplit(o.l)[1])
    else:
        res = '%s,%s' % (o.q, lstr(o.l)) + (',[%s]' % ','.join(str(b) for b in o.blocks) if o.blocks else '')
    return ('glue: ' if r.kind == 'glue' else '') + key + ' -> ' + res


def dm_rule(r):
    """(lemma name, before, after, doc) for tools/deepmind/dmproof.py; None for a halting rule."""
    if r.halt:
        return None
    L = 'L ' + left_disp(tok_cells('g' if r.kind == 'glue' else r.t))
    a = '%s %s> %s' % (L, r.q, right_in(r))
    if r.kind == 'rec':
        cells = sum((tok_cells(s) for s in r.stack), [])
        rr = 'R' if r.l0 == 'hd' else '1 ' * r.l0 + '0 R'
        b = 'L %s %s> %s' % (left_disp(cells), r.q0, rr)
    else:
        b = 'L %s> %s' % (r.out.q, right_out(r))
    return lemma_name(r), a, b, auto_doc(r)


RULES_HDR = '''import Machine

/-! Block rules of the model run (`%s`), generated by `%s` with `tools/deepmind/dmproof.py`. -/

namespace %s

open TM

'''


def rules_text(S, gen_name):
    sys.path.insert(0, os.path.join(ROOT, 'tools', 'py'))
    sys.path.insert(0, os.path.join(ROOT, 'tools', 'deepmind'))
    import dmproof
    byname = {}
    for r in list(S.GLUE) + list(S.EVENTS):
        d = dm_rule(r)
        if d:
            byname[d[0]] = d
    order = getattr(S, 'LEMMA_ORDER', None) or list(byname)
    assert sorted(order) == sorted(byname), (set(order) ^ set(byname))
    out = []
    for n in order:
        name, a, b, doc = byname[n]
        out.append(dmproof.prove_any(S.MACHINE, name, a, b, doc)[0])
    return (RULES_HDR % (getattr(S, 'MODEL_FILE', 'ModelRun.lean'), gen_name, S.NAMESPACE)
            + '\n\n'.join(out) + '\n\nend %s\n' % S.NAMESPACE)


# ---------------------------------------------------------------- Python checks
class TM:
    def __init__(self, text):
        self.d = {}
        for i, part in enumerate(text.split('_')):
            for b in (0, 1):
                tr = part[3 * b:3 * b + 3]
                self.d['ABCDEF'[i], b] = None if tr[2] in '-Z' else (int(tr[0]), tr[1], tr[2])

    def run_event(self, q, left, right, limit):
        """Run from `left` (nearest first) / head on right[0]; stop when the left part is used up (the head is
        back on the token's first cell): ('ex', q, right) or ('halt', steps) or None (out of steps)."""
        left, right = list(left), list(right)
        for n in range(limit):
            if not left:
                return ('ex', q, right)
            if not right:
                right = [0]
            tr = self.d[q, right[0]]
            if tr is None:
                return ('halt', n)
            w, mv, q = tr
            right[0] = w
            if mv == 'R':
                left.insert(0, right.pop(0))
            else:
                right.insert(0, left.pop(0))
        return None


def enc(Y):
    return sum(([0] + [1] * u for u in Y), [])


def trim(c):
    c = list(c)
    while c and c[-1] == 0:
        c.pop()
    return c


def match_l(p, l):
    var, c = lsplit(p)
    return (l >= c, l - c) if var else (l == c, 0)


def py_res(r, l, Y):
    if r.halt:
        return ('halt',)
    o = r.out
    var, c = lsplit(o.l)
    if o.absorb:
        h, t = (Y[0], Y[1:]) if Y else (0, [])
        return ('ex', o.q, h + c, t)
    return ('ex', o.q, (l + c) if var else c, [l if b == 'l' else b for b in o.blocks] + list(Y))


class PyModel:
    def __init__(self, S):
        self.S = S

    def glue(self, q, l, Y):
        for r in self.S.GLUE:
            ok, lv = match_l(r.lpat, l)
            if r.q == q and ok:
                return py_res(r, lv, Y)
        return None

    def ev(self, n, q, t, l, Y):
        if n == 0:
            return None
        for r in self.S.EVENTS:
            ok, lv = match_l(r.lpat, l)
            if not (r.q == q and r.t == t and ok):
                continue
            if r.kind != 'rec':
                return py_res(r, lv, Y)
            h, tl = (Y[0], Y[1:]) if Y else (0, [])
            o = self.ev(n - 1, r.q0, r.stack[0], *((h, tl) if r.l0 == 'hd' else (r.l0, Y)))
            for s in r.stack[1:]:
                if o is None or o[0] == 'halt':
                    return o
                o = self.glue(*o[1:]) if s == 'g' else self.ev(n - 1, o[1], s, o[2], o[3])
            return o
        return None


def check_rule(M, r, trials=40, rnd=random.Random(1)):
    """A rule against a direct run on concrete tapes; returns the halt step count (0 for exits)."""
    cells = tok_cells('g' if r.kind == 'glue' else r.t)
    var, c = lsplit(r.lpat)
    nst = set()
    for _ in range(trials):
        lv = rnd.randrange(0, 6) if var else 0
        Y = [rnd.randrange(0, 5) for _ in range(rnd.randrange(0, 4))]
        l = c + lv
        got = M.run_event(r.q, cells, [1] * l + enc(Y), 100000)
        if r.kind == 'rec':
            continue  # checked with the whole model
        want = py_res(r, lv, Y)
        if r.halt:
            assert got and got[0] == 'halt', (r.name, l, Y, got)
            nst.add(got[1])
        else:
            assert got and got[0] == 'ex' and got[1] == want[1] and trim(got[2]) == trim([1] * want[2] + enc(want[3])), \
                (r.name, l, Y, got, want)
    assert len(nst) <= 1, (r.name, nst)
    return nst.pop() if nst else 0


def check_model(S, trials, rnd=random.Random(2)):
    """The Python `ev` against direct runs, with the fuel of TOTAL (if given) as the fuel."""
    M, P = TM(S.MACHINE), PyModel(S)
    size = getattr(S, 'SIZE', None) or (lambda Y: sum(u + 1 for u in Y))
    events = [(q, t, l, fuel, outc) for (q, t, l, fuel, outc, _ih) in getattr(S, 'TOTAL', [])]
    if not events:
        events = [(r.q, r.t, r.lpat, None, None) for r in S.EVENTS if r.kind == 'rec']
    stats = {}
    for (q, t, l, fuel, outc) in events:
        dec = 0
        for i in range(trials):
            Y = [rnd.choice([0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 9]) for _ in range(rnd.randrange(0, 4 + i % 12))]
            n = eval_fuel(fuel, size(Y)) if fuel else 10 ** 6
            o = P.ev(n, q, t, l, Y)
            if o is None:
                assert not fuel, 'fuel %s too small for (%s,%d,%d) on %s' % (fuel, q, t, l, Y)
                continue
            dec += 1
            if outc:
                sz = eval_fuel(re.match(r'\S+\s*(.*)$', outc).group(1) or '0', size(Y))
                k = 'halt' if o[0] == 'halt' else o[1]
                ob = OBSERVED.setdefault(outc.split()[0], {}).setdefault(k, [set(), None])
                if o[0] != 'halt':
                    ob[0].add(o[2])
                    d = o[2] + size(o[3]) - sz
                    ob[1] = d if ob[1] is None else max(ob[1], d)
            got = M.run_event(q, tok_cells(t), [1] * l + enc(Y), 10 ** 7)
            if o[0] == 'halt':
                assert got and got[0] == 'halt', ((q, t, l, Y), o, got)
            else:
                assert got and got[0] == 'ex' and got[1] == o[1] and trim(got[2]) == trim([1] * o[2] + enc(o[3])), \
                    ((q, t, l, Y), o, got)
        stats[q, t, l] = dec
    return stats


OBSERVED = {}  # outcome predicate -> exit state (or 'halt') -> [ones seen, max of ones + size - s]


def observed_doc(p):
    ob = OBSERVED.get(p)
    if not ob:
        return 'nothing observed'
    parts = []
    for k in sorted(ob, key=str):
        if k == 'halt':
            parts.append('halt')
            continue
        ls = sorted(ob[k][0])
        parts.append('%s with l in {%s} and l + ysz Y ≤ s + %d'
                     % (k, ', '.join(map(str, ls[:8])) + (', ...' if len(ls) > 8 else ''), ob[k][1]))
    return '; '.join(parts)


def eval_fuel(expr, s):
    return eval(re.sub(r'ysz Y', str(s), expr))


# ---------------------------------------------------------------- main
def load(path):
    spec = importlib.util.spec_from_file_location('evspec', path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules['evmodel'] = sys.modules[__name__]
    spec.loader.exec_module(mod)
    return mod


def model_segment(text):
    a = text.index('/-! ## Events -/')
    b = text.index('/-! ## Termination')
    return text[a:b].rstrip('\n') + '\n'


def main(argv):
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('spec')
    ap.add_argument('--out')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--trials', type=int, default=300)
    ap.add_argument('--rules-only', action='store_true')
    ap.add_argument('--model-only', action='store_true')
    a = ap.parse_args(argv)
    S = load(a.spec)
    out = a.out or os.path.dirname(os.path.abspath(a.spec))
    M = TM(S.MACHINE)
    steps = {}
    for r in list(S.GLUE) + list(S.EVENTS):
        steps[r.name, r.kind] = check_rule(M, r)
    stats = check_model(S, a.trials)
    print('python checks: %d rules, model on %s random tails per event (decided: %s)'
          % (len(steps), a.trials, ', '.join('%s%d,%d:%d' % (k + (v,)) for k, v in stats.items())), file=sys.stderr)
    gen = os.path.relpath(os.path.abspath(a.spec), ROOT) if not hasattr(S, 'GEN_NAME') else S.GEN_NAME
    rules_file = getattr(S, 'RULES_FILE', 'ModelRules.lean')
    model_file = getattr(S, 'MODEL_FILE', 'ModelRun.lean')
    files = {}
    if not a.model_only:
        files[rules_file] = rules_text(S, gen)
    if not a.rules_only:
        body = model_text(S, lambda r: steps[r.name, r.kind])
        files[model_file] = body
    bad = 0
    for fn, txt in files.items():
        p = os.path.join(out, fn)
        if a.check:
            old = open(p).read()
            if fn == model_file:
                old, cmp = model_segment(old), txt
            else:
                cmp = txt
            same = old == cmp
            print('%s: %s' % (fn, 'same' if same else 'DIFFERS'), file=sys.stderr)
            if not same:
                bad = 1
                import difflib
                sys.stderr.writelines(difflib.unified_diff(old.splitlines(True), cmp.splitlines(True), 'existing', 'generated', n=1))
        else:
            if fn == model_file:
                txt = model_header(S) + txt + '\n' + skeleton_text(S) + '\nend %s\n' % S.NAMESPACE \
                    if getattr(S, 'TOTAL', None) else model_header(S) + txt + '\nend %s\n' % S.NAMESPACE
            open(p, 'w').write(txt)
            print('wrote', p, file=sys.stderr)
    if getattr(S, 'TOTAL', None):
        st = total_statement(S)
        if a.check and not a.rules_only:
            have = st in open(os.path.join(out, model_file)).read()
            print('ev_total statement: %s' % ('same' if have else 'DIFFERS'), file=sys.stderr)
            bad |= not have
    return bad


def model_header(S):
    imports = list(S.IMPORTS) + [os.path.splitext(getattr(S, 'RULES_FILE', 'ModelRules.lean'))[0]]
    return ('\n'.join('import ' + i for i in imports) + '\n\n'
            '/-! The block model of a local run, written by `tools/py/evmodel.py` from `%s`. -/\n\n'
            'namespace %s\n\nopen TM\n\n' % (getattr(S, 'GEN_NAME', 'its spec'), S.NAMESPACE))


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
