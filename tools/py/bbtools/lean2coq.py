"""Translate the shift rules of a holdout's Lean files into busycoq (Coq) lemmas.

    python3 -m bbtools.lean2coq HOLDOUT_DIR OUTDIR [--prefix P] [--files Rules.lean ...] [--only name ...]

reads `HOLDOUT_DIR/lean/Machine.lean` (the transition table `trans`) and the rule files (default: every
`lean/Rules*.lean`; `--files ALL`: every Lean file but Machine.lean), and writes `OUTDIR/<P>Base.v` (the tape vocabulary, `tm`, and the run lemmas, from
`tools/coq/RulesBase.v.in`), one `OUTDIR/<P><File>.v` per rule file, a `Makefile` and `report.json`.

A rule is a Lean theorem

    theorem name (x y : Nat) (L R : Tape) : steps (N) ⟨l, r, .Q⟩ = some ⟨l', r', .Q'⟩

over the tape terms `blank`, `cons b t`, `app w t`, `rep n w t` and tape variables.  It becomes the Coq lemma

    Lemma name (x y : nat) (L R : Tape) : l {{Q}}> r -->+ l' {{Q'}}> r'

in busycoq's semantics (both Lean `Cfg` and busycoq's `l {{q}}> r` have the head on the first cell of `r` and both
tape sides nearest cell first, so the terms carry over one for one).  The step count is dropped; `-->+` is stated
when the proof contains a concrete run of at least one step, else `-->*`.

The proof is translated, not searched for again.  Lean rule proofs written by `bbtools.symtm.prove` (and the
generators built on it) are a chain of `have` steps, each with its start and end configuration written out:

* `have h : steps n C = some C' := rfl`              ->  `run n` (busycoq's `multistep_c` under `vm_compute`)
* `have c : ∀ L R, steps s ⟨app u L, app w R, .q⟩ = some ⟨app u (app v L), R, .q⟩ := fun _ _ => rfl` and
  `have h : ... := cross_r trans c k Lt Rt`           ->  `cross_r q u w v (fun L R => ltac:(run s)) k Lt Rt`
  (and `cross_l` the same way)
* `have h : steps 0 C = some C' := by simp only [steps_zero, show X = Y from rep_rotate n x y y' rfl s]`
                                                       ->  `eq_l`/`eq_r` with `rep_rotate n x y y' eq_refl s`
* `exact steps_congr trans ... (steps_seq trans h0 (steps_seq trans h1 ...))` gives the order of the chain.

A theorem `step C = none` (a halting configuration) becomes `halted tm C`, proved by computation.
A theorem whose proof has another shape (it uses another theorem, induction, `simp` with other lemmas, ...) is not
translated; `report.json` lists it with the reason.  Coq, not this module, is the judge: every translated step is
checked by `coqc` (`make -C OUTDIR`).
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TEMPLATE = os.path.normpath(os.path.join(HERE, "..", "..", "coq", "RulesBase.v.in"))

# Lean names that would clash with names of the Coq vocabulary, the state constructors or Coq keywords.
RESERVED = {"A", "B", "C", "D", "E", "F", "S", "O", "tm", "rep", "run", "run1", "blank", "Tape", "sym", "S0", "S1",
            "fun", "forall", "exists", "match", "end", "with", "as", "in", "let", "if", "then", "else", "return",
            "at", "for", "struct", "Type", "Prop", "Set", "nat", "list", "app", "ee", "ep", "pe", "pp", "lia", "c",
            "eq_l", "eq_r", "cross_r", "cross_l", "rep_rotate", "L", "R", "h", "Lemma", "Proof", "Qed"}


class Unsupported(Exception):
    pass


def _read(path):
    with open(path) as f:
        return f.read()


def _write(path, text):
    with open(path, "w") as f:
        f.write(text)


# ---------------------------------------------------------------- tokens and terms
_TOK = re.compile(r"\s*(⟨|⟩|\(|\)|\[|\]|,|\.[A-Z]\w*|[A-Za-z_][\w'.]*|\d+|[+*/%^-]|:=|=|:)")


def tokenize(s):
    out, i = [], 0
    s = s.rstrip()
    while i < len(s):
        m = _TOK.match(s, i)
        if not m:
            raise Unsupported(f"cannot read {s[i:i + 30]!r}")
        out.append(m.group(1))
        i = m.end()
        while i < len(s) and s[i].isspace():
            i += 1
    return out


class P:
    """Recursive descent over a token list."""

    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def next(self):
        x = self.peek()
        if x is None:
            raise Unsupported("unexpected end")
        self.i += 1
        return x

    def expect(self, x):
        y = self.next()
        if y != x:
            raise Unsupported(f"expected {x!r}, got {y!r}")

    def done(self):
        return self.i >= len(self.t)

    # a natural-number expression: an atom, or a parenthesised expression kept as text
    def nat_atom(self):
        x = self.next()
        if x == "(":
            depth, parts = 1, []
            while True:
                y = self.next()
                if y == "(":
                    depth += 1
                elif y == ")":
                    depth -= 1
                    if depth == 0:
                        break
                parts.append(y)
            return ("nexp", parts)
        if re.fullmatch(r"\d+|[A-Za-z_][\w']*", x):
            return ("nexp", [x])
        raise Unsupported(f"not a count: {x!r}")

    def bool_(self):
        x = self.next()
        if x == "(":
            b = self.bool_()
            self.expect(")")
            return b
        if x in ("true", "false"):
            return x == "true"
        raise Unsupported(f"not a cell: {x!r}")

    def word(self):
        self.expect("[")
        w = []
        if self.peek() == "]":
            self.next()
            return tuple(w)
        while True:
            w.append(self.bool_())
            y = self.next()
            if y == "]":
                return tuple(w)
            if y != ",":
                raise Unsupported(f"bad list near {y!r}")

    def tape(self):
        x = self.next()
        if x == "(":
            t = self.tape()
            self.expect(")")
            return t
        if x == "blank":
            return ("blank",)
        if x == "cons":
            b = self.bool_()
            return ("cons", b, self.tape())
        if x == "app":
            w = self.word()
            return ("app", w, self.tape())
        if x == "rep":
            n = self.nat_atom()
            w = self.word()
            return ("rep", n, w, self.tape())
        if re.fullmatch(r"[A-Za-z_][\w']*", x) and x not in ("steps", "some", "true", "false"):
            return ("ctx", x)
        raise Unsupported(f"not a tape: {x!r}")

    def cfg(self):
        self.expect("⟨")
        l = self.tape()
        self.expect(",")
        r = self.tape()
        self.expect(",")
        q = self.next()
        if not re.fullmatch(r"\.[A-Z]\w*", q):
            raise Unsupported(f"not a state: {q!r}")
        self.expect("⟩")
        return (l, r, q[1:])

    # steps N C = some C'
    def steps_eq(self):
        self.expect("steps")
        n = self.nat_atom()
        c = self.cfg()
        self.expect("=")
        self.expect("some")
        c2 = self.cfg()
        return n, c, c2


def const_of(n):
    toks = n[1]
    if len(toks) == 1 and toks[0].isdigit():
        return int(toks[0])
    return None


# ---------------------------------------------------------------- Coq rendering
class Names:
    def __init__(self):
        self.map = {}

    def __call__(self, x):
        if x in self.map:
            return self.map[x]
        y = x.replace("'", "_")
        if y in RESERVED or y.startswith("_"):
            y = "v_" + y
        self.map[x] = y
        return y


def word_c(w):
    return "[" + "; ".join("S1" if b else "S0" for b in w) + "]"


def lin_of(toks):
    """A linear form {var: coeff, '': const} of a count, or None when it is not linear in + and *."""
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def atom():
        x = peek()
        pos[0] += 1
        if x == "(":
            v = expr()
            if peek() != ")":
                raise ValueError
            pos[0] += 1
            return v
        if x is not None and x.isdigit():
            return {"": int(x)}
        if x is not None and re.fullmatch(r"[A-Za-z_][\w']*", x):
            return {x: 1}
        raise ValueError

    def term():
        v = atom()
        while peek() == "*":
            pos[0] += 1
            w = atom()
            if set(v) <= {""}:
                v, w = w, v
            if not set(w) <= {""}:
                raise ValueError
            k = w.get("", 0)
            v = {x: a * k for x, a in v.items()}
        return v

    def expr():
        v = term()
        while peek() == "+":
            pos[0] += 1
            w = term()
            v = dict(v)
            for x, a in w.items():
                v[x] = v.get(x, 0) + a
        return v

    try:
        v = expr()
    except (ValueError, IndexError):
        return None
    return v if pos[0] == len(toks) else None


def nat_c(n, names):
    """A count in Coq, constant first when it is linear, so that `rep (2 + n) w s` unfolds by computation
    (Coq's addition recurses on its first argument, Lean's on its second)."""
    v = lin_of(n[1])
    if v is not None:
        parts = [(names(x) if a == 1 else f"{a} * {names(x)}") for x, a in sorted(v.items()) if x and a]
        k = v.get("", 0)
        if not parts:
            return str(k)
        s = " + ".join(parts)
        if k:
            return f"{k} + {s}" if len(parts) == 1 else f"{k} + ({s})"
        return s
    out = []
    for x in n[1]:
        if x == "%":
            out.append("mod")
        elif re.fullmatch(r"[A-Za-z_][\w']*", x):
            out.append(names(x))
        else:
            out.append(x)
    s = " ".join(out).replace("( ", "(").replace(" )", ")")
    return s


def tape_c(t, names):
    k = t[0]
    if k == "blank":
        return "blank"
    if k == "ctx":
        return names(t[1])
    if k == "cons":
        return f"{'S1' if t[1] else 'S0'} >> {tape_c(t[2], names)}"
    if k == "app":
        s = tape_c(t[2], names)
        for b in reversed(t[1]):
            s = f"{'S1' if b else 'S0'} >> {s}"
        return s
    if k == "rep":
        return f"rep ({nat_c(t[1], names)}) {word_c(t[2])} ({tape_c(t[3], names)})"
    raise ValueError(k)


def cfg_c(c, names):
    return f"({tape_c(c[0], names)}) {{{{{c[2]}}}}}> ({tape_c(c[1], names)})"


# ---------------------------------------------------------------- Lean files
def machine_text(lean_dir):
    """The machine of `trans` in Machine.lean, in the standard text form (states named by letters)."""
    src = _read(os.path.join(lean_dir, "Machine.lean"))
    rows = re.findall(r"\|\s*\.([A-Z])\s*,\s*(false|true)\s*=>\s*(none|some\s*\((true|false)\s*,\s*\.([LR])\s*,\s*\.([A-Z])\s*\))",
                      src)
    if not rows:
        raise Unsupported("no transition table in Machine.lean")
    tab = {}
    for q, r, act, w, d, q2 in rows:
        tab[(q, r == "true")] = "---" if act == "none" else f"{1 if w == 'true' else 0}{d}{q2}"
    states = sorted({q for q, _ in tab})
    return "_".join(tab[(q, False)] + tab[(q, True)] for q in states), states


def namespace(lean_dir):
    src = _read(os.path.join(lean_dir, "Machine.lean"))
    m = re.search(r"^namespace (\w+)", src, re.M)
    return m.group(1) if m else None


_THM = re.compile(r"^(?:private )?(?:theorem|lemma) (\S+)", re.M)


def theorem_blocks(src):
    """(name, doc, header, proof lines) of each theorem of a Lean file."""
    out = []
    ms = list(_THM.finditer(src))
    for j, m in enumerate(ms):
        end = ms[j + 1].start() if j + 1 < len(ms) else len(src)
        body = src[m.start():end]
        # cut at the next doc comment or top-level command
        cut = re.search(r"\n(?=/--|/-!|end |namespace |section |open |def |@\[|abbrev |inductive |structure |#)", body)
        if cut:
            body = body[:cut.start()]
        pre = src[:m.start()]
        dm = re.search(r"/--((?:(?!-/).)*)-/\s*$", pre, re.S)
        doc = " ".join(dm.group(1).split()) if dm else None
        if ":= by" in body:
            head, proof = body.split(":= by", 1)
        elif ":=" in body:
            head, proof = body.split(":=", 1)
            proof = "exact " + proof
        else:
            continue
        out.append((m.group(1), doc, head[m.end() - m.start():], proof))
    return out


def binders(head):
    """(nat vars, tape vars, statement text) of a theorem header `(x y : Nat) (L R : Tape) : stmt`."""
    i, nats, tapes = 0, [], []
    s = head.strip()
    while s.startswith("("):
        m = re.match(r"\(([^():]+):\s*(Nat|Tape)\s*\)\s*", s)
        if not m:
            raise Unsupported(f"binder {s[:40]!r}")
        (nats if m.group(2) == "Nat" else tapes).extend(m.group(1).split())
        s = s[m.end():]
    if s.startswith("{") or s.startswith("["):
        raise Unsupported("implicit or instance binders")
    if not s.startswith(":"):
        raise Unsupported(f"header {s[:40]!r}")
    return nats, tapes, s[1:]


def proof_items(proof):
    """The `have` items and the final `exact` of a proof, each as one line of text."""
    items, cur = [], None
    for line in proof.split("\n"):
        if not line.strip():
            continue
        ind = len(line) - len(line.lstrip())
        st = line.strip()
        if ind <= 2 and (st.startswith("have ") or st.startswith("exact ") or cur is None):
            if cur is not None:
                items.append(cur)
            cur = st
        else:
            cur += " " + st
    if cur is not None:
        items.append(cur)
    return items


# ---------------------------------------------------------------- one theorem
def translate(name, doc, head, proof, names_base):
    names = Names()
    names.map.update(names_base)
    nats, tapes, stmt = binders(head)
    bnd = (f" ({' '.join(names(v) for v in nats)} : nat)" if nats else "") + \
          (f" ({' '.join(names(v) for v in tapes)} : Tape)" if tapes else "")
    p = P(tokenize(stmt))
    if p.peek() == "step":
        # a halting configuration: step C = none
        p.next()
        c = p.cfg()
        p.expect("=")
        p.expect("none")
        if not p.done():
            raise Unsupported("statement is not one step equation")
        L = (["(** " + doc.replace("(*", "( *").replace("*)", "* )") + " *)"] if doc else []) + \
            [f"Lemma {names(name)}{bnd} :", f"  halted tm ({cfg_c(c, names)}).", "Proof. reflexivity. Qed."]
        return "\n".join(L) + "\n", names.map
    n_total, c0, c1 = p.steps_eq()
    if not p.done():
        raise Unsupported("statement is not one steps equation")
    other = set(re.findall(r"\b(?:steps_congr|steps_seq|cross_r|cross_l)\s+([\w.]+)", proof)) - {"trans"}
    if other:
        raise Unsupported(f"proof about another table: {sorted(other)[0]}")
    items = proof_items(proof)
    haves, clem, order = {}, {}, None
    for it in items:
        if it.startswith("have "):
            m = re.match(r"have (\w+) : (.*?) := (.*)$", it)
            if not m:
                raise Unsupported(f"have {it[:60]!r}")
            hn, st, just = m.groups()
            if st.startswith("∀ L R : Tape,"):
                q = P(tokenize(st[len("∀ L R : Tape,"):]))
                s, a, b = q.steps_eq()
                if just.strip() != "fun _ _ => rfl":
                    raise Unsupported(f"crossing lemma {hn} not by rfl")
                clem[hn] = (s, a, b)
                continue
            if re.fullmatch(r"\d+ = \d+", st.strip()) or re.fullmatch(r"[\w ()+*]+ = [\w ()+*]+", st.strip()) \
                    and "⟨" not in st:
                continue  # step-count bookkeeping (hn : 11 = 11 := by omega)
            q = P(tokenize(st))
            n, a, b = q.steps_eq()
            haves[hn] = (n, a, b, just.strip())
        elif it.startswith("exact "):
            order = re.findall(r"\b(h\w*)\b", it)
            order = [x for x in order if x in haves]
        else:
            raise Unsupported(f"proof line {it[:60]!r}")
    if not haves:
        raise Unsupported("no steps in the proof")
    if order is None or sorted(order) != sorted(haves):
        raise Unsupported("cannot read the order of the steps")
    segs = []
    for hn in order:
        n, a, b, just = haves[hn]
        if just == "rfl":
            k = const_of(n)
            if k is None:
                raise Unsupported(f"{hn}: rfl with symbolic count")
            segs.append(("run", a, b, k))
        elif just.startswith("cross_r trans ") or just.startswith("cross_l trans "):
            d = just[6]
            q = P(tokenize(just[len("cross_r trans "):]))
            cn = q.next()
            if cn not in clem:
                raise Unsupported(f"{hn}: unknown crossing lemma {cn}")
            k = q.nat_atom()
            lt = q.tape()
            rt = q.tape()
            if not q.done():
                raise Unsupported(f"{hn}: crossing arguments")
            s, ca, cb = clem[cn]
            sk = const_of(s)
            if sk is None:
                raise Unsupported(f"{cn}: symbolic count")
            # shapes: r: ⟨app u L, app w R⟩ -> ⟨app u (app v L), R⟩;  l: ⟨app w L, app u R⟩ -> ⟨L, app u (app v R)⟩
            try:
                if d == "r":
                    assert ca[0][0] == "app" and ca[0][2] == ("ctx", "L") and ca[1][0] == "app" and ca[1][2] == ("ctx", "R")
                    u, w = ca[0][1], ca[1][1]
                    assert cb[0][0] == "app" and cb[0][1] == u and cb[0][2][0] == "app" and cb[0][2][2] == ("ctx", "L")
                    v = cb[0][2][1]
                else:
                    assert ca[0][0] == "app" and ca[0][2] == ("ctx", "L") and ca[1][0] == "app" and ca[1][2] == ("ctx", "R")
                    w, u = ca[0][1], ca[1][1]
                    assert cb[1][0] == "app" and cb[1][1] == u and cb[1][2][0] == "app" and cb[1][2][2] == ("ctx", "R")
                    v = cb[1][2][1]
                assert ca[2] == cb[2]
            except AssertionError:
                raise Unsupported(f"{cn}: crossing lemma of unexpected shape")
            segs.append(("cross", a, b, (d, ca[2], u, w, v, sk, k, lt, rt)))
        elif just.startswith("by simp only [steps_zero"):
            m = re.match(r"by simp only \[steps_zero((?:, show .*? from .*?)*)\]$", just)
            if not m:
                raise Unsupported(f"{hn}: simp step")
            if const_of(n) != 0:
                raise Unsupported(f"{hn}: simp step that is not a 0-step equation")
            eqs = []
            parts = re.split(r", show ", m.group(1))[1:]
            for part in parts:
                sm = re.match(r".*? from\s+(\(?)rep_rotate (.*?)(\)\.symm)?$", part)
                if not sm or bool(sm.group(1)) != bool(sm.group(3)):
                    raise Unsupported(f"{hn}: rotation")
                q = P(tokenize(sm.group(2)))
                rn = q.nat_atom()
                x, y, y2 = q.word(), q.word(), q.word()
                if q.next() != "rfl":
                    raise Unsupported(f"{hn}: rotation")
                s_ = q.tape()
                eqs.append((rn, x, y, y2, s_))
            segs.append(("rot", a, b, eqs))
        else:
            raise Unsupported(f"{hn}: justification {just[:40]!r}")
    # the chain must join up
    if not (segs[0][1] == c0):
        raise Unsupported("first step does not start at the statement's start")
    for s1, s2 in zip(segs, segs[1:]):
        if s1[2] != s2[1]:
            raise Unsupported("steps do not join up")
    if segs[-1][2] != c1:
        raise Unsupported("last step does not end at the statement's end")

    first = next((i for i, s in enumerate(segs) if s[0] == "run" and s[3] >= 1), None)
    arrow = "-->+" if first is not None else "-->*"
    L = []
    if doc:
        L.append("(** " + doc.replace("(*", "( *").replace("*)", "* )") + " *)")
    L.append(f"Lemma {names(name)}{bnd} :")
    L.append(f"  {cfg_c(c0, names)} {arrow}")
    L.append(f"  {cfg_c(c1, names)}.")
    L.append("Proof.")
    for i, sg in enumerate(segs):
        kind, a, b = sg[0], sg[1], sg[2]
        if kind == "run":
            k = sg[3]
            if i == first:
                pf = f"run1 {k - 1}"
            elif k == 0:
                pf = "apply evstep_refl"
            else:
                pf = f"run {k}"
        elif kind == "cross":
            d, q, u, w, v, sk, k, lt, rt = sg[3]
            pf = (f"exact (cross_{d} {q} {word_c(u)} {word_c(w)} {word_c(v)} (fun L R => ltac:(run {sk})) "
                  f"({nat_c(k, names)}) ({tape_c(lt, names)}) ({tape_c(rt, names)}))")
        else:
            eqs = sg[3]
            if a[2] != b[2]:
                raise Unsupported("rotation changes the state")
            sides = []
            if not a[0] == b[0]:
                sides.append("l")
            if not a[1] == b[1]:
                sides.append("r")
            if len(sides) == 0:
                pf = "apply evstep_refl"
            elif not eqs:
                raise Unsupported(f"{hn}: rotation without its equation")
            elif len(sides) == 2:
                raise Unsupported("rotation on both sides")
            else:
                es = [f"rep_rotate ({nat_c(rn, names)}) {word_c(x)} {word_c(y)} {word_c(y2)} eq_refl ({tape_c(s_, names)})"
                      for rn, x, y, y2, s_ in eqs]
                if len(es) == 1:
                    close = f"first [exact ({es[0]}) | exact (eq_sym ({es[0]})) | rot_in ({es[0]}); reflexivity]"
                else:
                    close = " ".join(f"rot_in ({e});" for e in es) + " reflexivity"
                pf = f"apply eq_{sides[0]}; {close}"
        if i == len(segs) - 1:
            L.append(f"  {pf}.")
        else:
            ch = "ee" if first is None else ("ep" if i < first else ("pe" if i == first else "ee"))
            L.append(f"  apply ({ch} ({cfg_c(b, names)})); [{pf} |].")
    L.append("Qed.")
    return "\n".join(L) + "\n", names.map


# ---------------------------------------------------------------- driver
def coq_name(s):
    return re.sub(r"\W", "_", s)


def translate_dir(hdir, out, prefix=None, files=None, only=None):
    lean_dir = os.path.join(hdir, "lean")
    text, states = machine_text(lean_dir)
    ns = namespace(lean_dir)
    prefix = prefix or ((ns + "_") if ns else "M_")
    if files == ["ALL"]:
        files = sorted(f for f in os.listdir(lean_dir) if f.endswith(".lean") and f != "Machine.lean")
    files = files or sorted(f for f in os.listdir(lean_dir) if re.fullmatch(r"Rules\w*\.lean", f))
    os.makedirs(out, exist_ok=True)
    base = _read(TEMPLATE).replace("@MACHINE@", text).replace("@DIR@", os.path.basename(os.path.normpath(hdir)))
    _write(os.path.join(out, prefix + "Base.v"), base)
    report = {"machine": text, "dir": os.path.basename(os.path.normpath(hdir)), "files": {}}
    vfiles = [prefix + "Base.v"]
    for fn in files:
        src = _read(os.path.join(lean_dir, fn))
        fns = re.search(r"^namespace (\w+)", src, re.M)
        if ns and fns and fns.group(1) != ns:
            report["files"][fn] = {"coq": None, "translated": [], "skipped": {"*": f"about namespace {fns.group(1)}"}}
            continue
        if fn != "Machine.lean" and re.search(r"^\s*def trans\b", src, re.M):
            report["files"][fn] = {"coq": None, "translated": [], "skipped": {"*": "the file has its own table"}}
            continue
        thms, ok, bad = [], [], {}
        for name, doc, head, proof in theorem_blocks(src):
            if only and name not in only:
                continue
            try:
                txt, _ = translate(name, doc, head, proof, {})
                thms.append(txt)
                ok.append(name)
            except Unsupported as e:
                bad[name] = str(e)
        stem = coq_name(fn[:-5])
        vn = prefix + (stem if stem != "Base" else "BaseRules") + ".v"
        report["files"][fn] = {"coq": vn if thms else None, "translated": ok, "skipped": bad}
        if not thms:
            continue
        hdr = (f"(** The rules of [lean/{fn}] of {report['dir']}, translated by tools/py/bbtools/lean2coq.py;"
               f" do not edit by hand. *)\n\n"
               "From Coq Require Import Lists.List. Import ListNotations.\n"
               f"From BusyCoq Require Import {prefix}Base.\n"
               "Set Default Goal Selector \"!\".\nOpen Scope nat_scope.\n\n")
        _write(os.path.join(out, vn), hdr + "\n".join(thms))
        vfiles.append(vn)
    with open(os.path.join(out, "Makefile"), "w") as f:
        f.write("# BUSYCOQ: busycoq's verify/ directory, built (Individual62.vo).\nBUSYCOQ ?= ../busycoq/verify\n"
                f"VS := {' '.join(vfiles)}\nall: $(VS:.v=.vo)\n"
                "%.vo: %.v\n\tcoqc -Q $(BUSYCOQ) BusyCoq -Q . BusyCoq $<\n")
        for v in vfiles[1:]:
            f.write(f"{v[:-2]}.vo: {vfiles[0][:-2]}.vo\n")
    _write(os.path.join(out, "report.json"), json.dumps(report, indent=1))
    return report


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("holdout")
    ap.add_argument("out")
    ap.add_argument("--prefix")
    ap.add_argument("--files", nargs="*")
    ap.add_argument("--only", nargs="*")
    a = ap.parse_args(argv)
    r = translate_dir(a.holdout, a.out, a.prefix, a.files, set(a.only) if a.only else None)
    for fn, d in r["files"].items():
        print(f"{fn}: {len(d['translated'])} translated, {len(d['skipped'])} skipped -> {d['coq']}")
        for k, v in list(d["skipped"].items())[:10]:
            print(f"  skipped {k}: {v}")


if __name__ == "__main__":
    main(sys.argv[1:])
