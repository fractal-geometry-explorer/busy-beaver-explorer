"""Lean proofs of branches of the round map.  A round is played with symbolic block lengths (affine in q and m,
both arbitrary naturals); every decision of the rules must come out the same for all q, m, otherwise the class is
not one branch at these offsets and SymFail is raised.  The moves become a chain of lemmas: one `next` step each
(by `rfl` on the pattern of the rule, or by unfolding `sweepA` with the decided conditions), and `pops0` for the
plain gliders of a run.

branch(P, ns, name, b, c) with b, c = (coefficient of q, coefficient of m, constant) returns the Lean text of
`theorem name (q m : Nat) : iterA N ⟨[], false, [b, c]⟩ = some ⟨[], false, next round start⟩`."""


class SymFail(Exception):
    pass


class E:
    """a*q + b*m + c with integer coefficients"""
    def __init__(self, a=0, b=0, c=0):
        self.a, self.b, self.c = a, b, c

    def __add__(self, o):
        o = o if isinstance(o, E) else E(0, 0, o)
        return E(self.a + o.a, self.b + o.b, self.c + o.c)

    def __sub__(self, o):
        o = o if isinstance(o, E) else E(0, 0, o)
        return E(self.a - o.a, self.b - o.b, self.c - o.c)

    def scale(self, k):
        return E(self.a * k, self.b * k, self.c * k)

    def half(self):
        """floor(self / 2); needs even coefficients"""
        if self.a % 2 or self.b % 2:
            raise SymFail('parity of %s' % self)
        return E(self.a // 2, self.b // 2, self.c // 2)

    def odd(self):
        if self.a % 2 or self.b % 2:
            raise SymFail('parity of %s' % self)
        return self.c % 2 == 1

    def ge(self, k):
        """self >= k for all q, m >= 0, or self < k for all; else SymFail"""
        if self.a < 0 or self.b < 0:
            raise SymFail('sign of %s' % self)
        if self.c >= k:
            return True
        if self.a == 0 and self.b == 0:
            return False
        raise SymFail('%s >= %d' % (self, k))

    def const(self):
        return self.a == 0 and self.b == 0

    def val(self, q, m):
        return self.a * q + self.b * m + self.c

    def __str__(self):
        ts = [('%d * %s' % (k, v) if k != 1 else v) for k, v in ((self.a, 'q'), (self.b, 'm')) if k]
        if self.c or not ts:
            ts.append(str(self.c))
        return ' + '.join(ts)


def lst(xs):
    return '[' + ', '.join(xs) + ']'


def st(S, frame, B):
    """a state as Lean text; S top first, entries (text, sep); B texts"""
    return '⟨%s, %s, %s⟩' % (lst('(%s, .%s)' % (n, sp) for n, sp in S), 'true' if frame else 'false', lst(B))


SEP = {'B': 'bot', 'M': 'mark', 'S': 'seam'}


class Run:
    def __init__(self, P, b, c):
        self.P = P
        self.S = []                 # bottom first: [E, sep letter]
        self.frame = False
        self.B = [E(*b), E(*c)]
        self.segs = []              # (moves text, canonical before, canonical after, proof lines)

    def canon(self):
        return st([(str(n), SEP[sp]) for n, sp in reversed(self.S)], self.frame, [str(x) for x in self.B])

    def seg(self, moves, before, proof):
        self.segs.append((moves, before, self.canon(), proof))

    def step(self):
        S, B = self.S, self.B
        before = self.canon()
        below = [(str(n), SEP[sp]) for n, sp in reversed(S[:-1])]
        if self.frame:
            r, sp = S[-1]
            if len(B) < 2 or not B[0].ge(1) or not B[1].ge(1):
                raise SymFail('frame without two blocks')
            rest = [str(x) for x in B[2:]]
            b, c = B[0] - 1, B[1] - 1
            if r.ge(2):
                r0 = r.c % 2 if (r.a or r.b) else r.c % 2
                if r.a % 2 or r.b % 2:
                    raise SymFail('parity of the run %s' % r)
                j = (r - r0).half()
                pat = st([('%d + 2 * (%s)' % (r0, j), SEP[sp])] + below, True, ['%s + 1' % b, '%s + 1' % c] + rest)
                res = st([('%d' % r0, SEP[sp])] + below, True, ['%s + 1 + (%s)' % (b, j), '%s + 1 + 3 * (%s)' % (c, j)] + rest)
                S[-1][0] = E(0, 0, r0); B[0] = B[0] + j; B[1] = B[1] + j.scale(3)
                self.seg(str(j), before, ['have a1 : (%s : AState) = %s := by (try simp) <;> omega' % (before, pat),
                                          'have a2 : (%s : AState) = %s := by (try simp) <;> omega' % (res, self.canon()),
                                          'rw [a1, pops0, a2]'])
                return
            r0 = r.c
            top = lambda n: [('%d' % r0, SEP[sp])] + n
            blk = ['%s + 1' % b, '%s + 1' % c] + rest
            if sp == 'B':
                pat = st(top(below), True, blk); S.clear(); self.frame = False
                B[0] = B[0] + (1 if r0 == 1 else 0); B[1] = B[1] + 3
            elif sp == 'M' and r0 == 1:
                pat = st(top(below), True, blk); S.pop(); self.frame = False; B[0] = B[0] + 1; B[1] = B[1] + 3
            else:
                n, sp2 = S[-2]
                need = {('S', 1): 1, ('M', 0): 1, ('S', 0): 2}[(sp, r0)]
                if not n.ge(need):
                    raise SymFail('a short run under a %s' % SEP[sp])
                deeper = [(str(x), SEP[y]) for x, y in reversed(S[:-2])]
                pat = st(top([('%s + %d' % (n - need, need), SEP[sp2])] + deeper), True, blk)
                S.pop(); S[-1][0] = n - need
                if (sp, r0) == ('S', 1):
                    B[0] = B[0] + 2; B[1] = B[1] + 3
                elif (sp, r0) == ('M', 0):
                    B[1] = B[1] + 3
                else:
                    B[:] = [E(0, 0, 1), B[0] + 3] + B[1:]
            self.seg('1', before, ['have a1 : (%s : AState) = %s := by (try simp) <;> omega' % (before, pat),
                                   'have e : next %s = some %s := by' % (pat, self.canon()),
                                   '  have e0 : next %s = some _ := rfl' % pat,
                                   '  rw [e0]; first | done | ((try simp) <;> omega)',
                                   'rw [a1]; exact iterA_one _ _ e'])
            return
        # an opening
        if not B[0].ge(1):
            raise SymFail('opening on an empty block')
        P = self.P; hyps = []
        bp = B[0] - 1
        if S:
            n, sp = S[-1]
            if not n.ge(1):
                raise SymFail('opening on an empty run')
            pat = st([('%s + 1' % (n - 1), SEP[sp])] + below, False, ['%s + 1' % bp] + [str(x) for x in B[1:]])
            S[-1][0] = n - 1; S.append([E(0, 0, 1), 'S'])
        else:
            pat = st([], False, ['%s + 1' % bp] + [str(x) for x in B[1:]])
            S.append([E(0, 0, 1), 'B'])
        i = 0; s = B[0]; stxt = '(%s + 1)' % bp

        def fact(cond, truth):
            hyps.append('have h%d : %s%s := by omega' % (len(hyps), '' if truth else '¬ ', cond))

        while True:
            last = i == len(B) - 1
            odd = s.odd()
            fact('%s %% 2 = 1' % stxt, odd)
            if odd and not last:
                if not B[i + 1].ge(P['cross_min']):
                    raise SymFail('crossing into a short block')
                fact('1 ≤ %s' % B[i + 1], True); fact('2 ≤ %s' % B[i + 1], B[i + 1].ge(2))
                S[-1][0] = S[-1][0] + (s - 1).half(); S.append([E(0, 0, 1), 'M'])
                stxt = '(%s - 1)' % B[i + 1]; i += 1; s = B[i] - 1
                continue
            t = S[-1][0] + (s - 1 if odd else s).half()
            tt = '1 + %s / 2' % stxt
            if odd:
                if not t.ge(P['odd_loss']):
                    raise SymFail('odd end on a short run')
                fact('%d ≤ %s' % (P['odd_loss'], tt), True)
                S[-1][0] = t - P['odd_loss']; B[:] = [E(0, 0, x) for x in P['odd_blocks']]
            elif not last:
                if not B[i + 1].ge(1) or not t.ge(2):
                    raise SymFail('landing from a short run')
                fact('1 ≤ %s' % B[i + 1], True); fact('2 ≤ %s' % tt, True)
                rest = B[i + 2:]
                rest = [rest[0] + 3] + rest[1:] if rest else [E(0, 0, 3)]
                S[-1][0] = t - 2; B[:] = [B[i + 1]] + rest
            else:
                if not t.ge(4):
                    raise SymFail('even end on a short run')
                fact('4 ≤ %s' % tt, True)
                S[-1][0] = t - 4; B[:] = [E(0, 0, 1), E(0, 0, 6)]
            break
        self.frame = True
        names = ', '.join('h%d' % k for k in range(len(hyps)))
        self.seg('1', before, ['have a1 : (%s : AState) = %s := by (try simp) <;> omega' % (before, pat),
                               'have e : next %s = some %s := by' % (pat, self.canon())] + ['  ' + h for h in hyps] +
                 ['  show sweepA _ _ _ _ _ = _',
                  '  simp only [sweepA, bump3, %s, ↓reduceIte]' % names,
                  '  first | done | ((try simp) <;> omega)',
                  'rw [a1]; exact iterA_one _ _ e'])


def branch(P, name, b, c, doc, until=None):
    """until: stop at the first state for which until(run) holds instead of at the end of the round"""
    r = Run(P, b, c)
    start = r.canon(); n = 0
    while True:
        r.step(); n += 1
        if (until(r) if until else not r.S and not r.frame):
            break
        if n > 60:
            raise SymFail('no round end in 60 segments')
    total = '(%s)' % r.segs[-1][0]
    for sg in reversed(r.segs[:-1]):
        total = '(%s) + (%s)' % (sg[0], total)
    out = ['/-- %s -/' % doc,
           'theorem %s (q m : Nat) :' % name,
           '    iterA (%s) %s = some %s := by' % (total, start, r.canon())]
    for k, (mv, before, after, proof) in enumerate(r.segs):
        out.append('  have s%d : iterA (%s) %s = some %s := by' % (k, mv, before, after))
        out += ['    ' + ln for ln in proof]
    chain = 's%d' % (len(r.segs) - 1)
    for k in range(len(r.segs) - 2, -1, -1):
        chain = 'iterA_chain _ _ _ _ _ s%d (%s)' % (k, chain)
    out.append('  exact %s' % chain)
    return '\n'.join(out) + '\n', r


def find(P, name, beta, gamma, MB, MC, check=None):
    """the branch for b = beta mod MB, c = gamma mod MC at the smallest offsets where it is one branch; or None"""
    for kb in range(0, 4):
        for kc in range(0, 4):
            b = (MB, 0, beta + MB * kb); c = (0, MC, gamma + MC * kc)
            if b[2] < 1 or c[2] < 3:
                continue
            doc = ('Round starts `[b, c]` with b = %d mod %d (from %d) and c = %d mod %d (from %d).'
                   % (beta, MB, b[2], gamma, MC, c[2]))
            try:
                txt, r = branch(P, name, b, c, doc)
            except SymFail:
                continue
            if check:
                for q in range(4):
                    for m in range(4):
                        assert check([b[0] * q + b[2], c[1] * m + c[2]]) == tuple(x.val(q, m) for x in r.B)
            return txt, r, (b, c)
    return None


def all_branches(P, check=None):
    """the odd two-block classes: c mod 16, and for the classes that are not one branch there, c mod 64 and 256"""
    out = []
    for beta in (1, 3):
        todo = [(g, 16) for g in range(16)]
        while todo:
            gamma, MC = todo.pop(0)
            f = find(P, 'round_odd%d_c%d_mod%d' % (beta, gamma, MC), beta, gamma, 4, MC, check)
            if f:
                out.append((beta, gamma, MC) + f)
            elif MC < 256:
                todo += [(gamma + MC * k, MC * 4) for k in range(4)]
            else:
                out.append((beta, gamma, MC, None, None, None))
    return out
