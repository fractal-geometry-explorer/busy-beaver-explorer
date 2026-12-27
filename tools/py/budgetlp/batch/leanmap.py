"""A reader for the small subset of Lean 4 that the holdouts' counter maps are written in.

It parses `inductive`, `structure` and `def` declarations whose bodies use only: pattern-matching clauses,
`match`, `if`/`then`/`else`, single-line `let`, tuples, constructors, `some`/`none`, Nat arithmetic
(`+ - * / %`, truncated subtraction), comparisons and `∧ ∨ ¬`. `Evaluator` runs such a definition on values
supplied by an *ops* object, so the same code runs a map on numbers (to compare with Lean) and on symbolic
linear expressions (`symexec.py`, to extract guarded affine rules). Anything else raises `Unsupported`.
"""
import re


class Unsupported(Exception):
    pass


class Opaque:
    """A value we do not compute: a product of two counters, or the result of a helper we cannot read (in
    practice a step count). It may be carried around and dropped, but not tested, and it cannot be a counter
    of the next state."""

    def __repr__(self):
        return "<not computed>"


OPAQUE = Opaque()


KEYWORDS = {"if", "then", "else", "match", "with", "let", "fun", "do", "where", "deriving", "at", "by", "have",
            "show", "from", "in"}
TOK = re.compile(r"""
    (?P<ws>\s+)
  | (?P<num>\d+)
  | (?P<id>[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)
  | (?P<dotid>\.[A-Za-z_][A-Za-z0-9_']*)
  | (?P<proj>\.\d+)
  | (?P<sym>=>|:=|::|<=|>=|!=|==|&&|\|\||[()⟨⟩,|+\-*/%=≠<≤>≥∧∨¬!\[\]→×:;^])
""", re.X)


def strip_comments(s):
    s = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def tokenize(s):
    out, i, prev_end = [], 0, -1
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            raise Unsupported("cannot tokenize %r" % s[i:i + 30])
        k, t = m.lastgroup, m.group(0)
        if k != "ws":
            adj = (i == prev_end)
            if k == "id":
                # split a trailing numeric-free field chain: x.foo.bar stays one identifier (namespaces/fields)
                out.append(("id", t))
            elif k == "dotid":
                out.append(("field" if adj and out and out[-1][0] in ("id", "rp", "proj", "field") else "dotid",
                            t[1:]))
            elif k == "proj":
                out.append(("proj", int(t[1:])))
            elif k == "num":
                out.append(("num", int(t)))
            else:
                out.append(("rp" if t in (")", "⟩") else "sym", t))
            prev_end = m.end()
        i = m.end()
    return out


# ---------------------------------------------------------------------------------------------- declarations
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial )*"
                  r"(def|abbrev|inductive|structure|theorem|lemma|instance|example|namespace|end|open|section|"
                  r"import|set_option|attribute|macro|syntax|local|variable|universe|mutual|termination_by|"
                  r"decreasing_by|#\w+)\b", re.M)


def split_decls(text):
    text = strip_comments(text)
    ms = list(DECL.finditer(text))
    out = []
    for i, m in enumerate(ms):
        body = text[m.start():ms[i + 1].start() if i + 1 < len(ms) else len(text)]
        out.append((m.group(1), body))
    return out


class Module:
    """All parsable declarations of a set of Lean files (later files do not override earlier ones)."""

    def __init__(self, paths):
        self.defs, self.inductives, self.structs, self.raw = {}, {}, {}, {}
        self.fields = {}
        for p in paths:
            text = open(p, errors="ignore").read()
            for kind, body in split_decls(text):
                try:
                    if kind in ("def", "abbrev"):
                        m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:\w+ )*?(?:def|abbrev)\s+(\S+)", body)
                        name = m.group(1)
                        if name not in self.raw:
                            self.raw[name] = (p, body)
                    elif kind == "inductive":
                        self._inductive(body, p)
                    elif kind == "structure":
                        self._structure(body, p)
                except Unsupported:
                    pass

    def _inductive(self, body, p):
        m = re.match(r"inductive\s+(\S+)[^\n]*?(?:where|\n)", body)
        if not m:
            return
        name = m.group(1)
        ctors = []
        lines = []
        for line in re.findall(r"^\s*\|\s*(.+)$", body[m.end() - 1:], re.M):
            lines += [x for x in re.split(r"\s\|\s", line) if x.strip()]
        for line in lines:
            cm = re.match(r"([A-Za-z_][A-Za-z0-9_']*)\s*(.*)$", line.strip())
            cname, rest = cm.group(1), cm.group(2)
            args = []
            for names, ty in re.findall(r"\(([^:()]+):([^()]+)\)", rest):
                for n in names.split():
                    args.append((n, ty.strip()))
            rest2 = re.sub(r"\([^()]*\)", "", rest).strip()
            if rest2.startswith(":"):
                parts = [x.strip() for x in rest2[1:].split("→")]
                for k, ty in enumerate(parts[:-1]):
                    args.append(("a%d" % k, ty))
            elif rest2:
                raise Unsupported("constructor %s" % line)
            ctors.append((cname, args))
        if name not in self.inductives:
            self.inductives[name] = ctors
            self.raw["inductive " + name] = (p, body)

    def _structure(self, body, p):
        m = re.match(r"structure\s+(\S+)\s+where", body)
        if not m:
            return
        fields = []
        for line in body[m.end():].split("\n"):
            fm = re.match(r"\s*([A-Za-z_][A-Za-z0-9_' ]*?)\s*:\s*([^:=]+?)\s*(?::=.*)?$", line)
            if fm and not line.strip().startswith("deriving"):
                for n in fm.group(1).split():
                    fields.append((n, fm.group(2).strip()))
        if m.group(1) not in self.structs:
            self.structs[m.group(1)] = fields
            self.raw["structure " + m.group(1)] = (p, body)
            for i, (n, _) in enumerate(fields):
                self.fields.setdefault(n, (i, len(fields)))

    def get(self, name):
        if name not in self.defs:
            if name not in self.raw:
                return None
            try:
                self.defs[name] = parse_def(self.raw[name][1])
            except Unsupported as e:
                self.defs[name] = e
        if isinstance(self.defs[name], Unsupported):
            raise self.defs[name]
        return self.defs[name]

    def readable(self, name):
        try:
            return self.get(name) is not None
        except Unsupported:
            return False


class Def:
    def __init__(self, name, params, ret, body, clauses):
        self.name, self.params, self.ret, self.body, self.clauses = name, params, ret, body, clauses

    @property
    def argtypes(self):
        return [t for _, t in self.params]


def split_arrow(t):
    depth, cur, out = 0, "", []
    for ch in t:
        if ch in "(":
            depth += 1
        if ch in ")":
            depth -= 1
        if ch == "→" and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    out.append(cur.strip())
    return out


def parse_def(text):
    text = re.sub(r"^(?:@\[[^\]]*\]\s*)?(?:\w+ )*?(?:def|abbrev)\s+", "", text.strip())
    text = re.split(r"\n(?:termination_by|decreasing_by|deriving)\b", text)[0]
    m = re.match(r"(\S+)\s*", text)
    name = m.group(1)
    rest = text[m.end():]
    params = []
    while True:
        bm = re.match(r"\(([^:()]+):([^()]+(?:\([^()]*\))?[^()]*)\)\s*", rest)
        if not bm:
            break
        for n in bm.group(1).split():
            params.append((n, bm.group(2).strip()))
        rest = rest[bm.end():]
    if not rest.startswith(":"):
        raise Unsupported("def %s: no type" % name)
    rest = rest[1:]
    i_eq = rest.find(":=")
    i_bar = re.search(r"\n\s*\|", rest)
    if i_eq >= 0 and (i_bar is None or i_eq < i_bar.start()):
        ty, body = rest[:i_eq].strip(), rest[i_eq + 2:]
        body = re.sub(r"^(\s*let\b[^\n;]*)$", r"\1;", body, flags=re.M)
        e = Parser(tokenize(body)).parse_all()
        return Def(name, params, ty, e, None)
    if i_bar is None:
        raise Unsupported("def %s: no body" % name)
    ty, body = rest[:i_bar.start()].strip(), rest[i_bar.start():]
    parts = split_arrow(ty)
    for k, t in enumerate(parts[:-1]):
        params.append(("_arg%d" % k, t))
    body = re.sub(r"^(\s*let\b[^\n;]*)$", r"\1;", body, flags=re.M)
    P = Parser(tokenize(body))
    arms = P.arms()
    if P.i != len(P.t):
        raise Unsupported("def %s: trailing tokens %r" % (name, P.t[P.i:P.i + 5]))
    n_extra = len(parts) - 1
    return Def(name, params, parts[-1], None, (len(params) - n_extra, arms))


# --------------------------------------------------------------------------------------------------- parser
class Parser:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else ("eof", None)

    def eat(self, kind=None, val=None):
        tok = self.peek()
        if (kind and tok[0] != kind) or (val is not None and tok[1] != val):
            raise Unsupported("expected %s %s, got %r" % (kind, val, tok))
        self.i += 1
        return tok

    def at(self, val):
        tok = self.peek()
        return tok[0] in ("sym", "rp", "id") and tok[1] == val

    def parse_all(self):
        e = self.expr()
        if self.i != len(self.t):
            raise Unsupported("trailing tokens %r" % (self.t[self.i:self.i + 6],))
        return e

    def arms(self):
        arms = []
        while self.at("|"):
            self.eat()
            pats = [self.arith()]
            while self.at(","):
                self.eat()
                pats.append(self.arith())
            self.eat("sym", "=>")
            arms.append((pats, self.expr()))
        return arms

    def expr(self):
        if self.at("if"):
            self.eat()
            if self.peek()[0] == "id" and self.peek(1) == ("sym", ":"):  # if h : cond then ...
                self.eat()
                self.eat()
            c = self.expr()
            self.eat("id", "then")
            a = self.expr()
            self.eat("id", "else")
            return ("if", c, a, self.expr())
        if self.at("match"):
            self.eat()
            ds = [self.expr()]
            while self.at(","):
                self.eat()
                ds.append(self.expr())
            self.eat("id", "with")
            return ("match", ds, self.arms())
        if self.at("let"):
            self.eat()
            pat = self.arith()
            if self.at(":"):
                raise Unsupported("typed let")
            self.eat("sym", ":=")
            v = self.expr()
            self.eat("sym", ";")
            return ("let", pat, v, self.expr())
        if self.at("fun") or self.at("do"):
            raise Unsupported("fun/do")
        return self.orx()

    def orx(self):
        e = self.andx()
        while self.at("∨") or self.at("||"):
            self.eat()
            e = ("or", e, self.andx())
        return e

    def andx(self):
        e = self.notx()
        while self.at("∧") or self.at("&&"):
            self.eat()
            e = ("and", e, self.notx())
        return e

    def notx(self):
        if self.at("¬") or self.at("!"):
            self.eat()
            return ("not", self.notx())
        return self.cmp()

    def cmp(self):
        e = self.arith()
        tok = self.peek()
        if tok[0] == "sym" and tok[1] in ("=", "==", "≠", "!=", "<", "≤", "<=", ">", "≥", ">="):
            self.eat()
            op = {"==": "=", "!=": "≠", "<=": "≤", ">=": "≥"}.get(tok[1], tok[1])
            return ("cmp", op, e, self.arith())
        return e

    def arith(self):
        e = self.term()
        while self.at("+") or self.at("-"):
            op = self.eat()[1]
            e = ("bin", op, e, self.term())
        return e

    def term(self):
        e = self.power()
        while self.at("*") or self.at("/") or self.at("%"):
            op = self.eat()[1]
            e = ("bin", op, e, self.power())
        return e

    def power(self):
        e = self.app()
        if self.at("^"):
            self.eat()
            return ("bin", "^", e, self.power())
        return e

    def is_atom_start(self):
        k, v = self.peek()
        if k in ("num", "dotid"):
            return True
        if k == "id":
            return v not in KEYWORDS
        return k == "sym" and v in ("(", "⟨", "[")

    def app(self):
        if self.at("if") or self.at("match"):  # allowed as a trailing operand, e.g. `x + if c then 1 else 2`
            return self.expr()
        f = self.atom()
        args = []
        while self.is_atom_start():
            args.append(self.atom())
        return ("app", f, args) if args else f

    def atom(self):
        k, v = self.peek()
        if k == "num":
            self.eat()
            e = ("num", v)
        elif k == "dotid":
            self.eat()
            e = ("ctor", v)
        elif k == "id" and v not in KEYWORDS:
            self.eat()
            e = ("id", v)
        elif k == "sym" and v in ("(", "⟨"):
            close = ")" if v == "(" else "⟩"
            self.eat()
            if self.at(close):
                self.eat()
                e = ("unit",)
            else:
                items = [self.expr()]
                if self.at(":"):
                    raise Unsupported("type ascription")
                while self.at(","):
                    self.eat()
                    items.append(self.expr())
                self.eat("rp", close)
                e = items[0] if (len(items) == 1 and v == "(") else ("tuple", items, v == "⟨")
        elif k == "sym" and v == "[":
            raise Unsupported("list literal")
        else:
            raise Unsupported("unexpected token %r" % ((k, v),))
        while self.peek()[0] in ("proj", "field"):
            kk, vv = self.eat()
            e = ("proj", e, vv)
        return e


# ------------------------------------------------------------------------------------------------ evaluator
def C(name, *args):
    return ("C", name, tuple(args))


NONE = C("none")


def mk_tuple(items):
    """Lean tuples nest to the right: (a, b, c) = (a, (b, c))."""
    if len(items) == 1:
        return items[0]
    return ("T", items[0], mk_tuple(items[1:]))


class NoMatch(Exception):
    pass


class Evaluator:
    def __init__(self, module, ops, max_depth=60):
        self.m, self.ops, self.max_depth, self.depth = module, ops, max_depth, 0

    def call(self, name, args, top=False):
        if not top and name in self.m.raw and not self.m.readable(name):
            return OPAQUE  # a helper we cannot read: its value may be dropped, not used
        d = self.m.get(name)
        if d is None:
            raise Unsupported("unknown function %s" % name)
        if len(args) != len(d.params):
            raise Unsupported("partial application of %s" % name)
        self.depth += 1
        if self.depth > self.max_depth:
            raise Unsupported("recursion too deep in %s" % name)
        try:
            env = {n: a for (n, _), a in zip(d.params, args)}
            if d.clauses is None:
                return self.ev(d.body, env)
            first, arms = d.clauses
            return self.match(list(args[first:]), arms, env)
        finally:
            self.depth -= 1

    def match(self, vals, arms, env):
        for pats, body in arms:
            if len(pats) != len(vals):
                if len(pats) == 1 and len(vals) > 1:
                    raise Unsupported("arity of patterns")
                raise Unsupported("arity of patterns")
            e2 = dict(env)
            if all(self.pat(p, v, e2) for p, v in zip(pats, vals)):
                return self.ev(body, e2)
        raise NoMatch("no clause matches")

    def pat(self, p, v, env):
        k = p[0]
        ops = self.ops
        if k == "id":
            n = p[1]
            if n == "_":
                return True
            if n in ("true", "false"):
                if not isinstance(v, bool):
                    raise Unsupported("bool pattern on %r" % (v,))
                return v == (n == "true")
            if n == "none":
                return v == NONE
            if n.startswith("Nat.zero"):
                return ops.cmp("=", v, 0)
            if "." in n and n.split(".")[-1][:1].isupper() or self.is_ctor(n):
                return isinstance(v, tuple) and v[0] == "C" and v[1] == n.split(".")[-1] and not v[2]
            env[n] = v
            return True
        if k == "num":
            return ops.cmp("=", v, p[1])
        if k == "ctor":
            return isinstance(v, tuple) and v[0] == "C" and v[1] == p[1] and not v[2]
        if k == "bin" and p[1] == "+" and p[3][0] == "num":
            if not ops.cmp("≥", v, p[3][1]):
                return False
            return self.pat(p[2], ops.sub_exact(v, p[3][1]), env)
        if k == "app":
            f = p[1]
            name = f[1].split(".")[-1] if f[0] in ("ctor", "id") else None
            if name is None:
                raise Unsupported("pattern %r" % (p,))
            if not (isinstance(v, tuple) and v[0] == "C"):
                raise Unsupported("constructor pattern on %r" % (v,))
            if v[1] != name or len(v[2]) != len(p[2]):
                return False
            return all(self.pat(q, x, env) for q, x in zip(p[2], v[2]))
        if k == "tuple":
            items = p[1]
            cur = v
            for j, q in enumerate(items):
                if j == len(items) - 1:
                    if not self.pat(q, cur, env):
                        return False
                else:
                    if isinstance(cur, tuple) and cur[0] == "T":
                        if not self.pat(q, cur[1], env):
                            return False
                        cur = cur[2]
                    elif isinstance(cur, tuple) and cur[0] == "C" and len(cur[2]) == len(items):
                        return all(self.pat(q2, x, env) for q2, x in zip(items, cur[2]))
                    else:
                        raise Unsupported("tuple pattern on %r" % (cur,))
            return True
        raise Unsupported("pattern %r" % (p,))

    def is_ctor(self, n):
        return any(n == c for cs in self.m.inductives.values() for c, a in cs if not a)

    def ev(self, e, env):
        k = e[0]
        ops = self.ops
        if k == "num":
            return e[1]
        if k == "id":
            n = e[1]
            if n in env:
                return env[n]
            if n == "true":
                return True
            if n == "false":
                return False
            if n == "none":
                return NONE
            if "." in n:  # x.fst style or qualified constant/constructor
                head, *rest = n.split(".")
                if head in env:
                    v = env[head]
                    for f in rest:
                        v = self.proj(v, f)
                    return v
                base = rest[-1]
                if base in self.m.raw and not self.m.readable(base):
                    return OPAQUE
                if self.m.get(base) is not None and not self.m.get(base).params:
                    return self.call(base, [])
                return C(base)
            if n in self.m.raw and not self.m.readable(n):
                return OPAQUE
            d = self.m.get(n)
            if d is not None and not d.params:
                return self.call(n, [])
            if self.is_ctor(n):
                return C(n)
            raise Unsupported("unknown name %s" % n)
        if k == "ctor":
            return C(e[1])
        if k == "unit":
            return ("T",)
        if k == "tuple":
            return mk_tuple([self.ev(x, env) for x in e[1]])
        if k == "proj":
            return self.proj(self.ev(e[1], env), e[2])
        if k == "bin":
            a = self.ev(e[2], env)
            b = self.ev(e[3], env)
            return ops.bin(e[1], a, b)
        if k == "cmp":
            a, b = self.ev(e[2], env), self.ev(e[3], env)
            if self.is_plain(a) or self.is_plain(b):
                if e[1] == "=":
                    return a == b
                if e[1] == "≠":
                    return a != b
                raise Unsupported("order on non-numbers")
            return ops.cmp(e[1], a, b)
        if k == "and":
            return self.truth(e[1], env) and self.truth(e[2], env)
        if k == "or":
            return self.truth(e[1], env) or self.truth(e[2], env)
        if k == "not":
            return not self.truth(e[1], env)
        if k == "if":
            return self.ev(e[2], env) if self.truth(e[1], env) else self.ev(e[3], env)
        if k == "let":
            v = self.ev(e[2], env)
            e2 = dict(env)
            if not self.pat(e[1], v, e2):
                raise Unsupported("refutable let")
            return self.ev(e[3], e2)
        if k == "match":
            return self.match([self.ev(d, env) for d in e[1]], e[2], env)
        if k == "app":
            f, args = e[1], [self.ev(a, env) for a in e[2]]
            if f[0] == "ctor":
                return C(f[1], *args)
            if f[0] == "id":
                n = f[1]
                if n in env:
                    raise Unsupported("higher-order call")
                if n == "some":
                    return C("some", *args)
                if n in ("min", "max", "Nat.min", "Nat.max"):
                    return ops.minmax(n.split(".")[-1], args[0], args[1])
                if n in ("Nat.succ",):
                    return ops.bin("+", args[0], 1)
                if n == "not":
                    return not args[0]
                if n == "decide" and len(args) == 1:
                    return args[0]
                base = n.split(".")[-1]
                for nm in (n, base):
                    if nm in self.m.raw:
                        return self.call(nm, args)
                return C(base, *args)
            raise Unsupported("call of %r" % (f,))
        raise Unsupported("expression %r" % (k,))

    @staticmethod
    def is_plain(v):
        return isinstance(v, bool) or (isinstance(v, tuple) and v and v[0] in ("C", "T"))

    def truth(self, e, env):
        v = self.ev(e, env)
        if not isinstance(v, bool):
            raise Unsupported("condition is not a Bool/Prop: %r" % (v,))
        return v

    def proj(self, v, f):
        if isinstance(f, int):
            if isinstance(v, tuple) and v[0] == "T":
                return v[f]
            raise Unsupported("projection .%d of %r" % (f, v))
        if isinstance(v, tuple) and v[0] == "T" and f in self.m.fields:
            i, n = self.m.fields[f]
            cur = v
            for _ in range(i):
                cur = cur[2]
            return cur[1] if i < n - 1 else cur
        if f in ("fst", "snd") and isinstance(v, tuple) and v[0] == "T":
            return v[1 if f == "fst" else 2]
        raise Unsupported("field .%s" % f)


class IntOps:
    """Lean's Nat on Python ints."""

    def bin(self, op, a, b):
        if a is OPAQUE or b is OPAQUE:
            return OPAQUE
        if op == "+":
            return a + b
        if op == "-":
            return max(0, a - b)
        if op == "*":
            return a * b
        if op == "/":
            return a // b if b else 0
        if op == "%":
            return a % b if b else a
        if op == "^":
            return a ** b
        raise Unsupported(op)

    def sub_exact(self, a, b):
        return a - b

    def cmp(self, op, a, b):
        return {"=": a == b, "≠": a != b, "<": a < b, "≤": a <= b, ">": a > b, "≥": a >= b}[op]

    def minmax(self, which, a, b):
        return min(a, b) if which == "min" else max(a, b)


def show(v):
    """Tokens of a value, in the order Lean's Repr prints them (for comparing with #eval output)."""
    if isinstance(v, bool):
        return ["true" if v else "false"]
    if isinstance(v, int):
        return [str(v)]
    if v is OPAQUE:
        return ["?"]
    if v[0] == "C":
        out = [v[1]]
        for a in v[2]:
            out += show(a)
        return out
    if v[0] == "T":
        out = []
        for a in v[1:]:
            out += show(a)
        return out
    raise ValueError(v)
