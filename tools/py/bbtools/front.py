"""Write lean/Front.lean for a machine of bbtools.push: a round from a clean word never halts (tools/lean/TM/Front.lean).

Every rule below is run cell by cell here, with the visits behind it taken as given; the script writes the step counts
and the tapes at the seams, and Lean checks them.

usage: python3 -m bbtools.front MACHINE NAMESPACE > holdouts/MACHINE/lean/Front.lean
"""
import sys

from bbtools import push, tokens

N = 'ABCDEF'
TOK = {'d0': '010', 'd1': '110', 'd2': '100', 'sep': '1010'}


def lst(cells):
    return '[' + ', '.join('true' if c == '1' else 'false' for c in cells) + ']'


def app(cells, rest):
    return 'app %s %s' % (lst(cells), rest) if cells else rest


class Rules:
    def __init__(self, name):
        self.m = push.Machine(name)
        self.m.x = self.m.rule[self.m.e, 1][2]      # the state itself, also when it reads a 0 like E
        self.f = self.m.rule[self.m.d, 1][2]

    def run(self, cells, q, ends, u):
        """Visit `0 cells u` from state q.  ends: for each visit behind, (kind, end state, cell left, new tape).
        Returns the seams [(steps, tape, cells right of the head, state, kind)], then (steps, state, cell, cells, tape)."""
        c, i, n, rest, seams, k = ['0'] + list(cells), 0, 0, u, [], 0
        while True:
            if n and k < len(ends) and c[i] == '0' and (q == self.m.d and ends[k][0] == 'D' or
                                                        q == self.f and ends[k][0] == 'F' and i == len(c) - 1):
                kind, q2, b, new = ends[k]
                seams.append((n, app(c[i + 1:], '(%s)' % rest), c[:i][::-1], q, kind))
                c, rest, q, n, k = c[:i] + [b], new, q2, 0, k + 1
                i -= 1
                if i < 0:
                    return seams, (n, q, c[0], c[1:], rest)
                continue
            w, d, q = self.m.rule[q, int(c[i])]
            c[i] = w
            i -= d
            n += 1
            if i < 0:
                return seams, (n, q, c[0], c[1:], rest)
            if i >= len(c):
                raise ValueError('ran into the rest')

    def chain(self, seams, last, hyps):
        out = []
        for (n, tape, right, q, _), h in zip(seams, hyps):
            r = app(right, 'R')
            out.append('(Rch.trans (j := 0) (c\' := ⟨%s, cons false (%s), .%s⟩) ⟨%d, Nat.zero_le _, rfl⟩ <|\n      Rch.trans (%s (%s)) ' % (
                tape, r, N[q], n, h, r))
        if not seams:
            return '⟨%d, by decide, rfl⟩' % last[0]
        return '(' + '<|\n      '.join(out) + '⟨%d, Nat.zero_le _, rfl⟩' % last[0] + ')' * len(out) + ' : Rch _ _ _ _).le (by omega)'

    def rule(self, name, cells, inner, start='D', blank=False, word=None):
        """One rule: from state D (a visit) or F (a pass) into `cells u`.  inner: the visits (D) or passes ((q, cell)) behind."""
        m, vs = self.m, 'vwxyst'[:len(inner)]
        ends = [()]
        for v, k in zip(vs, inner):
            ends = [c + (e,) for c in ends for e in ([('D', q, '0', v) for q in dict.fromkeys((m.e, m.x))] if k == 'D'
                                                     else [('F', k[0], k[1], v)])]
        q0, u = m.d if start == 'D' else self.f, 'blank' if blank else 'u'
        proofs, hyps, two = [], [], m.x != m.e
        for ch in ends:
            seams, last = self.run(cells + '0' * 16 * blank, q0, ch, u)
            assert len(seams) == len(inner), (name, seams)
            hyps = [('V k%s (%s) %s' % (v, x[1], v)) if k == 'D' else
                    'Pass (%s) .%s .%s %s k%s (%s) %s' % (self.t, N[self.f], N[k[0]], 'true' if k[1] == '1' else 'false', v, x[1], v)
                    for x, v, k in zip(seams, vs, inner)]
            use = ['h%s' % v if two or k != 'D' else 'h%s.e' % v for v, k in zip(vs, inner)]
            term = self.chain(seams, last, use)
            if start == 'D':
                assert last[2] == '0' and last[1] in (m.e, m.x), (name, last)
                term = '⟨.%s, %s, fun R => %s⟩' % (N[last[1]], '.inl rfl' if last[1] == m.e else '.inr rfl', term)
            else:
                term = 'fun R => ' + term
            proofs.append(term)
            out = app(''.join(last[3]).rstrip('0') if blank else last[3], last[4])
        k = ' + '.join('k' + v for v in vs) or '1'
        goal = lambda c, o: ('V (%s) (%s) (%s)' % (k, c, o) if start == 'D' else 'Pass (%s) .%s .%s %s (%s) (%s) (%s)' % (
            self.t, N[self.f], N[last[1]], 'true' if last[2] == '1' else 'false', k, c, o))
        self.ends[name] = (N[last[1]], last[2])
        head = 'theorem %s%s%s : %s := by\n' % (
            name, '' if blank else ' {%s : Tape}' % ' '.join('u' + vs) + (' {%s : Nat}' % ' '.join('k' + v for v in vs) if vs else ''), ''.join('\n    (h%s : %s)' % x for x in zip(vs, hyps)),
            goal(app(cells, u), 'word ' + word if word else out))
        if blank:
            long = lambda c: app(c, 'blank')
            raw = last[3]
            body = '  have r : %s :=\n    %s\n  simpa [word, tk, Tok.cells, cons_false_blank] using r\n' % (goal(long(cells + '0' * 16), long(raw)), proofs[0])
        elif two and 'D' in inner:
            body = ''.join('  %sobtain ⟨_, rfl | rfl, h%s⟩ := h%s\n' % ('all_goals ' if j else '', v, v) for j, v in enumerate(vs))
            body += ''.join('  · exact %s\n' % t for t in proofs)
        else:
            body = '  exact %s\n' % proofs[0]
        self.out.append('set_option maxRecDepth 4000 in\n' * blank + head + body)


# what lies behind the digit 1 at the front -> (visits behind it, the proof that the word it leaves takes any number of visits)
LAST = {
    'two': '(({}.tk B .sep).tk B .sep)',
    '1LA0': '((((all_word B u).tk B .sep).step (B.o1 _)).tk B .sep)',
    '1LA1': '(((p.z B).tk B .d1).tk B .sep)',
    'z': '(((p.z B).tk B .d2).tk B .sep)',
    'a': '((p.2.tk B .d2).tk B .sep)',
    'o': '((p.1.tk B .d0).tk B .sep)',
}
BY_TOKEN = {
    '1LA1LF_0LC0RE_1LA': ((0, '1LA0'), (0, '1LA1'), (1, 'two'), (2, '1LA|')),
    '1LA1LF_0LC0RE_1LE': ((2, 'two'), (0, 'two'), (0, 'z'), (0, 'a')),
    '1LA1LF_0LC0RA_0LB': ((2, 's1'), (1, 's0'), (0, 'o'), (1, 'a|')),
    '1LA1LF_0LC0RA_0LE': ((3, 's2'), (1, 's0'), (0, 'o'), (1, 'a|')),
    '1LA0RD_0RB0LD_1RC1RF_1RA': ((1, 'two'), (0, 'two'), (0, 'z'), (0, 'a')),
    '0LD0RF_1LB0RE_0RC0LE_1RD1RA': ((1, 'two'), (0, 'two'), (0, 'z'), (0, 'a')),
}


def bound(name):
    """The largest T for which `runs` in TM.FrontRun counts 10 ** T steps in ROUNDS rounds: in each round, the most visits
    left at a digit 1."""
    most = (max((n - 1 for _, mode, n, t in path if mode == 'F' and t == 1), default=0) for path in tokens.rounds(name, ROUNDS))
    return len(str(sum(most))) - 1


def write(name, ns):
    r = Rules(name)
    m = r.m
    mirror = push.TABLES[name][0]
    r.t, r.out, r.ends = 'mir trans' if mirror else 'trans', [], {}
    D, E, X = N[m.d], N[m.e], N[m.x]
    r.rule('t0', '010', '')
    r.rule('t1', '110', '')
    r.rule('t2', '100', 'D')
    r.rule('ts', '1010', 'DD')
    r.rule('zr', '0', '')
    r.rule('o1', '1110', '')
    r.rule('o2', '1100', '')
    r.rule('os', '11010', '')
    tail = []
    key = [k for k in BY_TOKEN if k in name]
    blank = '  | nil => exact (all_word B %s).step (fb.le (Nat.zero_le _))\n'
    start = '\ntheorem a1 : A1 (V 0) := by\n  intro l g\n'
    toks = dict(zip('010 110 100 1010'.split(), ('.d0', '.d1', '.d2', '.sep')))

    def clean(cells):
        cells, o = cells + '0000', []
        while cells.strip('0'):
            t = next(t for t in toks if cells.startswith(t))
            o.append(toks[t])
            cells = cells[len(t):]
        return '[' + ', '.join(o) + ']'
    one = key[0] if key else 'B' if '1LE1LA_1RF0LF' in name else 'A' if '0RA_0RE---' in name or '1RC1LA_0RB---' in name else (
        'G' if name.endswith('0LA---') else 'F')
    seams, last = r.run('10110' + '0' * 16, m.d, [], 'blank')
    e = clean(''.join(last[3])[4:])
    blank = blank % clean(''.join(last[3]))
    if key:
        r.rule('fb', '10110', '', blank=True, word=clean(''.join(last[3])))
    if key:
        tail.append(start + '  cases l with\n' + blank + '  | cons t u =>\n    have p := g.2.1.p.1\n')
        tail[-1] += '    obtain ⟨v, hv, av⟩ := (all_word B u).next\n    obtain ⟨w, hw, aw⟩ := av.next\n'
        tail[-1] += '    obtain ⟨x, hx, ax⟩ := aw.next\n    obtain ⟨y, hy, ay⟩ := ax.next\n    cases t with\n'
        for (t, c), (n, how) in zip(TOK.items(), BY_TOKEN[key[0]]):
            r.rule('f' + t, '10110' + c, 'D' * n)
            args = ''.join(' h' + v for v in 'vwxy'[:n])
            if how == '1LA|':
                tail[-1] += ('    | sep =>\n      have q := (g.2.2 rfl 2).2\n'
                             '      exact ((q.tk B .d1).tk B .sep).step (fsep (visit₁ B u) (visit B u 1))\n')
            elif how == 'a|':
                tail[-1] += ('    | sep =>\n      obtain ⟨s, hs, as⟩ := (p.2.tk B .d2).next\n'
                             '      exact (as.tk B .sep).step (fsep hs)\n')
            elif how in ('s0', 's1', 's2'):     # the visits to u, then one to 1010 u
                a = ['(all_word B u)', 'av', 'aw'][n - 1]
                tail[-1] += ('    | %s =>\n      obtain ⟨s, hs, as⟩ := (%s.tk B .sep).next\n'
                             '      exact (as.tk B .sep).step (f%s%s hs)\n') % (t, a, t, ''.join(' h' + v for v in 'vw'[:n - 1]))
            else:
                a = ['(all_word B u)', 'av', 'aw', 'ax', 'ay'][n]
                tail[-1] += '    | %s => exact %s.step (f%s%s)\n' % (t, LAST[how].format(a), t, args or '.le (Nat.zero_le _)')
    elif '1LE1LA_1RF0LF' in name:
        r.rule('f1', '10110', 'D')
        tail.append(start + '  obtain ⟨v, hv, av⟩ := g.p.1.1.next\n  exact (av.tk B .sep).step (f1 hv)\n')
    elif '0RA_0RE---' in name or '1RC1LA_0RB---' in name:
        r.rule('f1', '10110', 'DD')
        tail.append(start + '  obtain ⟨w, hw, aw⟩ := g.p.2.2.next\n  exact (aw.tk B .d0).step (f1 (visit₁ B l) hw)\n')
    else:
        la = name.endswith('0LA---')
        B = 1
        F = N[r.f]
        r.rule('fE', '10110', [(m.e, '0'), 'D'])
        r.rule('fB', '10110', [(B, '1'), 'D'])
        if la:
            r.rule('p0E', '010', [(m.e, '0')], 'F')
            r.rule('p0B', '010', [(B, '1')], 'F')
            r.rule('p1', '110', 'D', 'F')
            r.rule('p2', '100', 'D', 'F')
            r.rule('ps', '1010', 'DDD', 'F')
        else:
            r.rule('p0', '010', '', 'F')
            r.rule('p1E', '110', [(m.e, '0'), 'D'], 'F')
            r.rule('p1B', '110', [(B, '1'), 'D'], 'F')
            r.rule('p2', '100', 'DD', 'F')
            r.rule('ps', '1010', 'DD', 'F')
        r.rule('pn', '', '', 'F', blank=True)
        tail.append(PASS.format(t=r.t, F=F, E=E) + (PASS_LA if la else PASS_LC))
    print(HEAD.format(name=name, ns=ns, t=r.t, D=D, E=E, X=X, mir='  (Read in a mirror.)' if mirror else ''))
    print('\n'.join(r.out))
    print(BASE)
    print(''.join(tail))
    tables = '(%s) rows %s' % (r.t, '(.inl rfl)' if m.x == m.a else '(.inr rfl)')
    T = bound(name)
    long = ('steps_of_mir <| ' if mirror else '') + 'runs_bound rows %s cbase one_ok start (k := %d) (f := %d) (by decide +kernel)' % (tables.split('rows ')[1], ROUNDS, FUEL)
    rule = ONE[one][0].format(e=e).split(' ', 2)     # the table's rule, its number and its word at the end, if any
    args = ' '.join('_' for _ in rule[1:])
    stop = lambda what: '(%s_%s %s)' % (rule[0], what, args) if args else '%s_%s' % (rule[0], what)
    # tables C and D share a middle piece
    print(FOOT.format(X1='X' + rule[0][-1].replace('D', 'C'), shape=stop('shape'),
                      end3='halts_stops rows %s cbase one_ok %s start %s' % (
                          tables.split('rows ')[1], stop('any'), '(mir_of_halts h)' if mirror else 'h'),
                      one=ONE[one][0].format(e=e), ok=ONE[one][1], T=T, k=ROUNDS, long=long, ns=ns, t=r.t, start=clean(push.TABLES[name][3]), D=D, E=E, X=X, A=N[m.a], n=push.TABLES[name][2],
                      end2='fun h => not_halts_of_runs rows %s cbase one_ok start H %s' % (
                          tables.split('rows ')[1], '(mir_of_halts h)' if mirror else 'h'),
                      end='fun h => not_halts_of_clean (%s) rows %s base a1 start H %s' % (
                          r.t, '(.inl rfl)' if m.x == m.a else '(.inr rfl)', '(mir_of_halts h)' if mirror else 'h')))


HEAD = """import Push
import TM.FrontRun
import TM.FrontStop

/-!
# {name}: a round from a clean word never halts

An instance of `tools/lean/TM/Front.lean`, written by `tools/py/bbtools/front.py`.  A word is clean if it is made of the
digits `010`, `110`, `100` and the separator `1010`, with blank tape behind.{mir}  Kernel only.
-/

namespace {ns}.Front

open TM TM.Push TM.Front {ns}.Push

/-- One visit, in at least `k` steps. -/
abbrev V : Nat → Tape → Tape → Prop := Visit ({t}) .{D} .{E} .{X}
"""
BASE = """theorem base : Base (V 0) where
  t0 _ := t0.le (Nat.zero_le _)
  t1 _ := t1.le (Nat.zero_le _)
  t2 h := t2 h
  ts h h' := ts h h'
  z _ := zr.le (Nat.zero_le _)
  o0 h h' := ts h h'
  o1 _ := o1.le (Nat.zero_le _)
  o2 _ := o2.le (Nat.zero_le _)
  os _ := os.le (Nat.zero_le _)

abbrev B := base

/-- The same rules with their steps. -/
theorem cbase : CBase V where
  pos := Visit.pos (by decide) (by decide)
  t0 _ := t0
  t1 _ := t1
  t2 h := t2 h
  ts h h' := ts h h'
  z _ := zr
  o1 _ := o1
"""
# the table's rule at a digit 1 -> its name in `TM.FrontRun`, and the proof
ONE = {
    'A': ('oneA', 'oneA_ok cbase (visit₁ B) fun h h\' => f1 h h\''),
    'B': ('oneB', 'oneB_ok cbase fun h => f1 h'),
    '1LA1LF_0LC0RE_1LA': ('oneE', '''oneE_ok cbase (visit B) fb (fun _ => fd0) (fun _ => fd1) (fun h => fd2 h) fun h h' => fsep h h\''''),
    'F': ('oneF', '''oneF_ok cbase (fun h h' => fE h h') (fun h h' => fB h h') (fun _ => p0) (fun h h' => p1E h h')
    (fun h h' => p1B h h') (fun h h' => p2 h h') (fun h h' => ps h h') pn'''),
    'G': ('oneG', '''oneG_ok cbase (visit B) (fun h h' => fE h h') (fun h h' => fB h h') (fun h => p0E h) (fun h => p0B h)
    (fun h => p1 h) (fun h => p2 h) (fun h h' h'' => ps h h' h'') pn (by simp [word, tk, Tok.cells, cons_false_blank])'''),
}
C1 = '''by
  refine oneC_ok cbase fb (fun h => ?_) (fun _ => fd1) (fun _ => fd2) fun _ => fsep
  rw [Nat.add_comm] at h
  obtain ⟨j, k, v, f, h, l⟩ := h.pop
  exact ⟨j, k, v, fd0 f, h, l⟩'''
C2 = '''by
  refine oneC_ok cbase fb (fun h => ?_) (fun _ => fd1) (fun _ => fd2) fun _ => fsep
  rw [Nat.add_comm] at h
  obtain ⟨j, k, v, f, h, l⟩ := h.pop
  obtain ⟨j', k', w, f', h, l'⟩ := h.pop
  exact ⟨j + j', k', w, fd0 f f', h, by omega⟩'''
D1 = '''by
  refine oneD_ok cbase fb (fun h => ?_) (fun h => fd1 h) (fun _ => fd2) fun h => fsep h
  rw [Nat.add_comm] at h
  obtain ⟨j, k, v, f, h, l⟩ := h.pop
  exact ⟨j, k, v, h, l, fun g => fd0 f g⟩'''
D2 = '''by
  refine oneD_ok cbase fb (fun h => ?_) (fun h => fd1 h) (fun _ => fd2) fun h => fsep h
  rw [Nat.add_comm] at h
  obtain ⟨j, k, v, f, h, l⟩ := h.pop
  obtain ⟨j', k', w, f', h, l'⟩ := h.pop
  exact ⟨j + j', k', w, h, by omega, fun g => fd0 f f' g⟩'''
ONE.update({
    '1LA1LF_0LC0RE_1LE': ('oneC 2 {e}', C2), '1LA1LF_0LC0RA_0LB': ('oneD 1 {e}', D1), '1LA1LF_0LC0RA_0LE': ('oneD 2 {e}', D2),
    '1LA0RD_0RB0LD_1RC1RF_1RA': ('oneC 1 {e}', C1), '0LD0RF_1LB0RE_0RC0LE_1RD1RA': ('oneC 1 {e}', C1)})
ROUNDS, FUEL = 200, 10000
PASS = """
/-- What a run into a clean word from state {F} does. -/
theorem pass (l : List Tok) (g : G (V 0) l) :
    (∃ r, Pass ({t}) .{F} .{E} false 0 (word l) r ∧ All (V 0) (z r)) ∨ ∃ r, Pass ({t}) .{F} .B true 0 (word l) r ∧ All (V 0) (o r) := by
  induction l with
"""
PASS_LA = """  | nil => exact .inl ⟨_, pn.le (Nat.zero_le _), (all_word B [.d0, .d2]).cast (by simp [word, tk, Tok.cells, cons_false_blank])⟩
  | cons t u ih =>
    have p := g.2.1.p.1
    cases t with
    | d0 =>
      rcases ih g.2.1 with ⟨r, h, a⟩ | ⟨r, h, a⟩
      · exact .inl ⟨_, p0E h, a.tk B .d0⟩
      · exact .inl ⟨_, p0B h, a.tk B .d0⟩
    | d1 =>
      obtain ⟨x, h, a⟩ := (p.z B).next
      exact .inl ⟨_, p1 h, a.tk B .d0⟩
    | d2 =>
      obtain ⟨x, h, a⟩ := (all_word B u).next
      exact .inr ⟨_, p2 h, a.tk B .sep⟩
    | sep =>
      obtain ⟨x, h, a⟩ := (g.2.2 rfl 2).2.next
      exact .inl ⟨_, ps (visit₁ B u) (visit B u 1) h, a.tk B .d0⟩
"""
PASS_LC = """  | nil => exact .inr ⟨_, pn.le (Nat.zero_le _), (all_word B [.d2]).cast (by simp [word, tk, Tok.cells, cons_false_blank])⟩
  | cons t u ih =>
    have p := g.2.1.p.1
    cases t with
    | d0 => exact .inr ⟨_, p0.le (Nat.zero_le _), (all_word B u).tk B .sep⟩
    | d1 =>
      rcases ih g.2.1 with ⟨r, h, a⟩ | ⟨r, h, a⟩
      · obtain ⟨x, h', a⟩ := a.next
        exact .inl ⟨_, p1E h h', a.tk B .d0⟩
      · obtain ⟨x, h', a⟩ := a.next
        exact .inl ⟨_, p1B h h', a.tk B .d0⟩
    | d2 =>
      obtain ⟨x, h, a⟩ := (p.z B).next
      obtain ⟨y, h', a⟩ := a.next
      exact .inl ⟨_, p2 h h', a.tk B .d0⟩
    | sep =>
      obtain ⟨x, h, a⟩ := p.2.next
      obtain ⟨y, h', a⟩ := a.next
      exact .inl ⟨_, ps h h', a.tk B .d0⟩
"""
A1_PASS = """
theorem a1 : A1 (V 0) := by
  intro l g
  rcases pass l g with ⟨r, h, a⟩ | ⟨r, h, a⟩
  · obtain ⟨x, h', a⟩ := a.next
    exact (a.tk B .sep).step (fE h h')
  · obtain ⟨x, h', a⟩ := a.next
    exact (a.tk B .sep).step (fB h h')
"""
PASS_LA += A1_PASS
PASS_LC += A1_PASS
FOOT = """/-- **A round that starts from a clean word ends.** -/
theorem round_ends (l : List Tok) : ∃ y, V 0 (a (word l)) y :=
  let ⟨y, h, _⟩ := (front B a1 l).next
  ⟨y, h⟩

theorem start : TM.steps ({t}) {n} (blankCfg .A) = some (cfg .{A} (word {start})) := by
  have e : word {start} = y₀ := by simp [word, tk, Tok.cells, y₀, cons_false_blank]
  rw [e]; exact Push.start

/-- **If every round leaves a clean word, this machine never halts from blank tape**: a halt needs a round, starting from
a clean word, that leaves a word with cells out of step. -/
theorem not_halts_of_clean_rounds (H : ∀ k y, Rounds (V 0) (word {start}) k y → ∃ l, y = word l) : ¬ HaltsFromBlank :=
  {end}

/-! ## The rounds as arithmetic -/

/-- What the table does with the front at a digit 1. -/
abbrev one : One := {one}

theorem one_ok : one.Ok V :=
  {ok}

/-- **If the program on digits and separators never stops, this machine never halts from blank tape.** -/
theorem not_halts_of_program (H : ∀ k, ∃ f, (runs one f k {start} 0).isSome) : ¬ HaltsFromBlank :=
  {end2}

/-- The kernel runs {k} rounds: **the machine is still running after `10 ^ {T}` steps.** -/
theorem runs_long : ∃ c, TM.steps trans (10 ^ {T}) (blankCfg .A) = some c :=
  {long}

/-! ## Where the program can stop (`tools/lean/TM/FrontStop.lean`) -/

/-- **If this machine halts, some round of the program stops**, after `k` complete rounds. -/
theorem stop_of_halts (h : HaltsFromBlank) : ∃ k l, Reach one {start} k l ∧ Stops one ⟨.F, 1, l⟩ :=
  {end3}

/-- **What a stop in a word of digits needs**: the word is some 0s, a middle piece (nothing, or a digit 1 and an `x` with
`{X1} x`), 2s, a digit 0 or 1 where the program stops, and a rest; and fewer than `3 ^ k` visits arrive, where `k` is the number
of digits before that 0 or 1. -/
theorem stop_shape {{l : List Tok}} (hl : .sep ∉ l) {{n : Nat}} (h : Stops one ⟨.F, n, l⟩) :
    ∃ i m b v, (m = [] ∨ ∃ x, {X1} x ∧ m = .d1 :: x) ∧ Twos b v ∧ l = List.replicate i .d0 ++ (m ++ v) ∧
      n < 3 ^ (i + m.length + b) :=
  h.shape {shape} hl

/-- **A word of digits that ends in 2 stops the program only if few visits arrive**: fewer than `3 ^ (d - 2)` for `d` digits. -/
theorem stop_few {{l : List Tok}} (hl : .sep ∉ l) {{n : Nat}} (h : Stops one ⟨.F, n, l ++ [.d2]⟩) : 3 * n < 3 ^ l.length :=
  h.few {shape} hl

end {ns}.Front"""

if __name__ == '__main__':
    write(*sys.argv[1:3])
