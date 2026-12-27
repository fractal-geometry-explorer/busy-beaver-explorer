"""First-order formulas over (N, +, <, =, constants, k-automatic sequences), decided by automata.

Syntax (precedence from loose to tight: quantifiers, <->, ->, |, &, ~):

    E n. A i < 303. S[n+i] = 1          exists / forall are written E / A (or `exists` / `forall`);
                                        `Q x < t.` and `Q x <= t.` are bounded quantifiers
    T[i] = T[i+n]   T[n] != 1   P[n, k] = 1   T[2*n+1] < U[n]
    2*n + 3 <= m - i                    terms are linear with integer coefficients
    $run(n, L)                          a predicate defined earlier with `Checker.define`
    true  false  ( ... )

Variables range over the natural numbers.  An atom that reads a sequence at a negative index is false (so is the
same atom with != in place of =).  Sequence values must be integers to be compared with < or with constants.
"""
import re

from . import dfa as D
from .seq import AutSeq

_TOK = re.compile(r"\s*(<->|->|<=|>=|!=|[A-Za-z_][A-Za-z_0-9']*|\d+|[()\[\],.:~&|<>=+\-*$])")
_QUANT = {"E": "E", "A": "A", "exists": "E", "forall": "A"}


class ParseError(ValueError):
    pass


class _Parser:
    def __init__(self, text):
        self.toks = []
        pos = 0
        text = text.rstrip()
        while pos < len(text):
            m = _TOK.match(text, pos)
            if not m:
                raise ParseError("cannot read %r" % text[pos:pos + 20])
            self.toks.append(m.group(1))
            pos = m.end()
        self.i = 0

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, t=None):
        x = self.peek()
        if x is None or (t is not None and x != t):
            raise ParseError("expected %r, found %r (token %d)" % (t, x, self.i))
        self.i += 1
        return x

    def parse(self):
        f = self.formula()
        if self.peek() is not None:
            raise ParseError("unexpected %r (token %d)" % (self.peek(), self.i))
        return f

    def formula(self):
        if self._at_quant():
            q = _QUANT[self.take()]
            vs = [self.var()]
            bound = None
            while self.peek() == ",":
                self.take()
                vs.append(self.var())
            if self.peek() in ("<", "<="):
                rel = self.take()
                bound = (rel, self.term())
            if self.peek() not in (".", ":"):
                raise ParseError("expected '.' after quantified variables, found %r" % self.peek())
            self.take()
            body = self.formula()
            if bound is not None:
                for v in vs:
                    g = ("cmp", bound[0], ("lin", {v: 1}, 0), bound[1])
                    body = ("and", g, body) if q == "E" else ("imp", g, body)
            for v in reversed(vs):
                body = ("q", q, v, body)
            return body
        return self.iff()

    def var(self):
        v = self.take()
        if not re.match(r"[A-Za-z_]", v) or v in _QUANT or v in ("true", "false"):
            raise ParseError("bad variable name %r" % v)
        return v

    def iff(self):
        f = self.imp()
        while self.peek() == "<->":
            self.take()
            f = ("iff", f, self.imp())
        return f

    def imp(self):
        f = self.orf()
        if self.peek() == "->":
            self.take()
            return ("imp", f, self.imp())
        return f

    def orf(self):
        f = self.andf()
        while self.peek() == "|":
            self.take()
            f = ("or", f, self.andf())
        return f

    def andf(self):
        f = self.notf()
        while self.peek() == "&":
            self.take()
            f = ("and", f, self.notf())
        return f

    def _at_quant(self):
        return self.peek() in _QUANT and self.i + 1 < len(self.toks) and \
            re.match(r"[A-Za-z_]", self.toks[self.i + 1]) is not None and self.toks[self.i + 1] not in _QUANT

    def notf(self):
        if self.peek() == "~":
            self.take()
            return ("not", self.notf())
        return self.atom()

    def atom(self):
        t = self.peek()
        if self._at_quant():        # a quantifier as an operand extends to the end of the enclosing group
            return self.formula()
        if t == "true":
            self.take()
            return ("const", True)
        if t == "false":
            self.take()
            return ("const", False)
        if t == "$":
            self.take()
            name = self.take()
            self.take("(")
            args = []
            if self.peek() != ")":
                args.append(self.term())
                while self.peek() == ",":
                    self.take()
                    args.append(self.term())
            self.take(")")
            return ("pred", name, args)
        if t == "(":
            # a parenthesised formula or a parenthesised term: try the formula first
            save = self.i
            try:
                self.take("(")
                f = self.formula()
                self.take(")")
                if self.peek() not in ("=", "!=", "<", "<=", ">", ">=", "+", "-", "*"):
                    return f
            except ParseError:
                pass
            self.i = save
        lhs = self.term()
        rel = self.peek()
        if rel not in ("=", "!=", "<", "<=", ">", ">="):
            raise ParseError("expected a comparison, found %r (token %d)" % (rel, self.i))
        self.take()
        rhs = self.term()
        return ("cmp", rel, lhs, rhs)

    # terms: ("lin", {var: coef}, const)  or  ("seq", name, [lin, ...])
    def term(self):
        t = self.product()
        while self.peek() in ("+", "-"):
            op = self.take()
            u = self.product()
            if t[0] != "lin" or u[0] != "lin":
                raise ParseError("arithmetic on sequence values is not supported")
            sg = 1 if op == "+" else -1
            co = dict(t[1])
            for v, a in u[1].items():
                co[v] = co.get(v, 0) + sg * a
            t = ("lin", co, t[2] + sg * u[2])
        return t

    def product(self):
        t = self.peek()
        if t is None:
            raise ParseError("unexpected end")
        if t == "-":
            self.take()
            u = self.product()
            if u[0] != "lin":
                raise ParseError("arithmetic on sequence values is not supported")
            return ("lin", {v: -a for v, a in u[1].items()}, -u[2])
        if t.isdigit():
            self.take()
            c = int(t)
            if self.peek() == "*":
                self.take()
                u = self.product()
                if u[0] != "lin":
                    raise ParseError("arithmetic on sequence values is not supported")
                return ("lin", {v: c * a for v, a in u[1].items()}, c * u[2])
            return ("lin", {}, c)
        if t == "(":
            self.take()
            u = self.term()
            self.take(")")
            return u
        if re.match(r"[A-Za-z_]", t):
            self.take()
            if self.peek() == "[":
                self.take()
                args = [self.term()]
                while self.peek() == ",":
                    self.take()
                    args.append(self.term())
                self.take("]")
                if any(a[0] != "lin" for a in args):
                    raise ParseError("nested sequence indices are not supported")
                return ("seq", t, args)
            if t in _QUANT or t in ("true", "false"):
                raise ParseError("%r is reserved" % t)
            return ("lin", {t: 1}, 0)
        raise ParseError("unexpected %r (token %d)" % (t, self.i))


def parse(text):
    return _Parser(text).parse()


def free_vars(f):
    t = f[0]
    if t == "const":
        return set()
    if t == "q":
        return free_vars(f[3]) - {f[2]}
    if t == "not":
        return free_vars(f[1])
    if t in ("and", "or", "imp", "iff"):
        return free_vars(f[1]) | free_vars(f[2])
    if t == "cmp":
        return _tvars(f[2]) | _tvars(f[3])
    if t == "pred":
        s = set()
        for a in f[2]:
            s |= _tvars(a)
        return s
    raise ValueError(t)


def _tvars(t):
    if t[0] == "lin":
        return {v for v, a in t[1].items() if a}
    s = set()
    for a in t[2]:
        s |= _tvars(a)
    return s


_RELS = {"=": lambda a, b: a == b, "!=": lambda a, b: a != b, "<": lambda a, b: a < b, "<=": lambda a, b: a <= b,
         ">": lambda a, b: a > b, ">=": lambda a, b: a >= b}


class Checker:
    """Holds named sequences and predicates of one base and decides formulas about them."""

    def __init__(self, k, verbose=False):
        self.k = k
        self.seqs = {}
        self.preds = {}
        self.verbose = verbose
        self.peak = 0               # largest intermediate automaton seen (states)
        self._fresh = 0

    # ---- vocabulary -------------------------------------------------------------------------------------------------
    def add_seq(self, name, seq):
        if seq.k != self.k:
            raise ValueError("sequence %s is %d-automatic, checker base is %d" % (name, seq.k, self.k))
        self.seqs[name] = seq.normalized()
        return self

    def define(self, name, text, params=None):
        """Define the predicate $name(params) by a formula.  `params` fixes the argument order (default: sorted
        free variables)."""
        f = parse(text)
        fv = sorted(free_vars(f))
        if params is None:
            params = fv
        params = list(params)
        if set(fv) - set(params):
            raise ValueError("free variables %s not among the parameters" % sorted(set(fv) - set(params)))
        A = self.compile(f)
        self.preds[name] = (params, A)
        return A

    def add_pred(self, name, params, A):
        self.preds[name] = (list(params), A)

    # ---- compiling -------------------------------------------------------------------------------------------------
    def _note(self, A, what):
        if A.n > self.peak:
            self.peak = A.n
        if self.verbose:
            print("  %-8s %6d states  vars %s" % (what, A.n, ",".join(A.vars)))
        return A

    def fresh(self):
        self._fresh += 1
        return "#%d" % self._fresh

    def compile(self, f):
        """The automaton of a parsed formula (or text) over its free variables."""
        if isinstance(f, str):
            f = parse(f)
        t = f[0]
        k = self.k
        if t == "const":
            return D.const_bool(k, f[1])
        if t == "not":
            return self._note(D.complement(self.compile(f[1])), "not")
        if t == "and":
            return self._note(D.conj(self.compile(f[1]), self.compile(f[2])), "and")
        if t == "or":
            return self._note(D.disj(self.compile(f[1]), self.compile(f[2])), "or")
        if t == "imp":
            return self._note(D.binop(self.compile(f[1]), self.compile(f[2]), lambda a, b: (not a) or b), "->")
        if t == "iff":
            return self._note(D.binop(self.compile(f[1]), self.compile(f[2]), lambda a, b: a == b), "<->")
        if t == "q":
            A = self.compile(f[3])
            if f[1] == "E":
                return self._note(D.exists(A, f[2]), "E " + f[2])
            return self._note(D.forall(A, f[2]), "A " + f[2])
        if t == "cmp":
            return self._note(self._cmp(f[1], f[2], f[3]), "atom")
        if t == "pred":
            return self._note(self._pred(f[1], f[2]), "$" + f[1])
        raise ValueError(t)

    def _lin_atom(self, rel, lhs, rhs):
        co = dict(lhs[1])
        for v, a in rhs[1].items():
            co[v] = co.get(v, 0) - a
        c = lhs[2] - rhs[2]
        k = self.k
        if rel == "=":
            return D.linear(k, co, c, "=")
        if rel == "!=":
            return D.complement(D.linear(k, co, c, "="))
        if rel == "<":
            return D.linear(k, co, c, "<")
        if rel == "<=":
            return D.linear(k, co, c, "<=")
        neg = {v: -a for v, a in co.items()}
        return D.linear(k, neg, -c, "<" if rel == ">" else "<=")

    def _bind(self, args, used):
        """Variables for index terms: a plain variable not used yet stands for itself, anything else gets a fresh
        variable tied to the term by an equation.  Returns (names, [(fresh, term)])."""
        names, ties = [], []
        for a in args:
            vs = [v for v, c in a[1].items() if c]
            if a[2] == 0 and len(vs) == 1 and a[1][vs[0]] == 1 and vs[0] not in used:
                names.append(vs[0])
                used.add(vs[0])
            else:
                x = self.fresh()
                names.append(x)
                ties.append((x, a))
        return names, ties

    def _tie(self, A, ties):
        for x, a in ties:
            co = dict(a[1])
            co[x] = co.get(x, 0) - 1
            A = D.exists(D.conj(A, D.linear(self.k, co, a[2], "=")), x)
        return A

    def _seq_tracks(self, seq, names):
        """Transition table of `seq` with its tracks renamed to `names` and re-sorted."""
        V = tuple(sorted(names))
        if list(V) == list(names):
            return V, seq.delta
        perm = D._letter_maps(self.k, V, tuple(names))
        return V, [[row[perm[l]] for l in range(len(perm))] for row in seq.delta]

    def _cmp(self, rel, lhs, rhs):
        if lhs[0] == "lin" and rhs[0] == "lin":
            return self._lin_atom(rel, lhs, rhs)
        op = _RELS[rel]
        if lhs[0] == "lin":         # constant on the left: flip
            lhs, rhs = rhs, lhs
            flip = {"<": ">", ">": "<", "<=": ">=", ">=": "<="}
            op = _RELS[flip.get(rel, rel)]
        sa = self._get_seq(lhs)
        used = set()
        na, ties = self._bind(lhs[2], used)
        Va, da = self._seq_tracks(sa, na)
        if rhs[0] == "lin":
            if rhs[1] and any(rhs[1].values()):
                raise ParseError("a sequence value can only be compared with a constant or a sequence value")
            c = rhs[2]
            A = D.minimize(D.DFA(self.k, Va, da, [op(o, c) for o in sa.out], sa.init))
            return self._tie(A, ties)
        sb = self._get_seq(rhs)
        nb, ties2 = self._bind(rhs[2], used)
        Vb, db = self._seq_tracks(sb, nb)
        V, delta, pairs = D.raw_product(self.k, Va, da, sa.init, Vb, db, sb.init)
        A = D.minimize(D.DFA(self.k, V, delta, [op(sa.out[a], sb.out[b]) for a, b in pairs], 0))
        return self._tie(A, ties + ties2)

    def _get_seq(self, t):
        name = t[1]
        if name not in self.seqs:
            raise ParseError("unknown sequence %r" % name)
        s = self.seqs[name]
        if len(t[2]) != s.dim:
            raise ParseError("sequence %s takes %d indices" % (name, s.dim))
        return s

    def _pred(self, name, args):
        if name not in self.preds:
            raise ParseError("unknown predicate $%s" % name)
        params, A = self.preds[name]
        if len(args) != len(params):
            raise ParseError("$%s takes %d arguments" % (name, len(params)))
        # rename every parameter to a fresh variable, then tie the fresh variables to the argument terms
        fresh = [self.fresh() for _ in params]
        A = D.rename(A, {p: x for p, x in zip(params, fresh) if p in A.vars})
        for x, a in zip(fresh, args):
            if x not in A.vars:
                continue
            co = dict(a[1])
            co[x] = co.get(x, 0) - 1
            A = D.exists(D.conj(A, D.linear(self.k, co, a[2], "=")), x)
        return A

    # ---- answers -------------------------------------------------------------------------------------------------
    def decide(self, text):
        """Truth of a sentence."""
        A = self.compile(text)
        if A.vars:
            raise ValueError("free variables: %s" % ", ".join(A.vars))
        return A.truth()

    def max(self, text):
        """Largest value of the one free variable of the formula (None if no value, inf if unbounded)."""
        return self.compile(text).max()

    def min(self, text):
        return self.compile(text).min()

    def witness(self, text):
        return self.compile(text).witness()

    def seq_from_formulas(self, cases, var="n"):
        """The sequence whose value at `var` is v when formula cases[v] holds (dim 1).  The formulas must be
        pairwise exclusive and cover every n; this is checked."""
        k = self.k
        autos = [(v, self.compile(f)) for v, f in cases.items()]
        for v, A in autos:
            if A.vars not in ((var,), ()):
                raise ValueError("formula for %r has free variables %s" % (v, A.vars))
        # joint product of the case automata
        cur = D.DFA(k, (var,), [[0] * k], [True], 0)
        delta, tags = cur.delta, [()]
        init = 0
        V = (var,)
        for v, A in autos:
            if not A.vars:
                A = D.DFA(k, (var,), [[0] * k], [A.acc[A.init]], 0)
            V2, d2, pairs = D.raw_product(k, V, delta, init, A.vars, A.delta, A.init)
            tags = [tags[a] + ((v,) if A.acc[b] else ()) for a, b in pairs]
            delta, init = d2, 0
        out = []
        for tg in tags:
            if len(tg) != 1:
                raise ValueError("cases are not exclusive and exhaustive (some n has values %s)" % (list(tg),))
            out.append(tg[0])
        return AutSeq(k, delta, out, 0, 1).minimized()


# ---- brute force, for tests ---------------------------------------------------------------------------------------------

def brute(f, env, seqs, B, preds=None):
    """Evaluate a parsed formula with every unbounded quantifier restricted to values below B."""
    t = f[0]
    if t == "const":
        return f[1]
    if t == "not":
        return not brute(f[1], env, seqs, B, preds)
    if t == "and":
        return brute(f[1], env, seqs, B, preds) and brute(f[2], env, seqs, B, preds)
    if t == "or":
        return brute(f[1], env, seqs, B, preds) or brute(f[2], env, seqs, B, preds)
    if t == "imp":
        return (not brute(f[1], env, seqs, B, preds)) or brute(f[2], env, seqs, B, preds)
    if t == "iff":
        return brute(f[1], env, seqs, B, preds) == brute(f[2], env, seqs, B, preds)
    if t == "q":
        e2 = dict(env)
        if f[1] == "E":
            for x in range(B):
                e2[f[2]] = x
                if brute(f[3], e2, seqs, B, preds):
                    return True
            return False
        for x in range(B):
            e2[f[2]] = x
            if not brute(f[3], e2, seqs, B, preds):
                return False
        return True
    if t == "cmp":
        a = _bval(f[2], env, seqs)
        b = _bval(f[3], env, seqs)
        if a is None or b is None:
            return False
        return _RELS[f[1]](a, b)
    if t == "pred":
        params, g = preds[f[1]]
        vals = [_bval(a, env, seqs) for a in f[2]]
        if any(v is None or v < 0 for v in vals):
            return False
        return brute(g, dict(zip(params, vals)), seqs, B, preds)
    raise ValueError(t)


def _bval(t, env, seqs):
    if t[0] == "lin":
        return sum(a * env[v] for v, a in t[1].items()) + t[2]
    idx = [_bval(a, env, seqs) for a in t[2]]
    if any(i < 0 for i in idx):
        return None
    s = seqs[t[1]]
    return s[tuple(idx)]
