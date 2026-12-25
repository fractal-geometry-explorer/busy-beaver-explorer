"""Turn DeepMind's Lean reduction files (google-deepmind/cryptids) into stand-alone, runnable plain Lean.

usage: python3 tools/outside/dm_extract.py SRC MACHINE...        write holdouts/<machine>/outside/dm_map.lean again
       python3 tools/outside/dm_extract.py SRC --new MACHINE     try a machine that has no entry in maps.json

SRC holds one checkout per name in SOURCES. A file with a computable step function (highLevelNext, next, stepMacro or
stepStack) gives a program that calls it. A file that only proves its rules, `f args [tm]⊢⁺ g args'`, gives one Lean
function per rule. Proofs, propositions and Mathlib are dropped; prelude.lean has stand-ins for the tape types.

This is a text transformation, not a compiler: Lean checks that the result is well typed, and check_maps.py checks its
tapes against the machine's own run. maps.json records, for each machine, which definitions had to be left out.
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
LEAN = os.environ.get("LEAN", "/opt/lean-4.34.0/bin/lean")
# checkout folder under SRC: what it is
SOURCES = {"dm": "main", "dm108": "pull request 108", "dm109": "pull request 109", "dm121": "pull request 121"}
# files of the main checkout that define things other files use, in order of preference
SHARED = ["BB6/Accelerations/Stack", "Defs/Segmented", "Defs/Transducer", "WordRunStack", "Defs/WordRun", "Defs/Odometer",
          "BB6/Accelerations/WordRunReduction/Common", "WordRLE", "Defs/GuardedStack", "Defs/OneSidedWordStack",
          "Calculi/PairStackA", "Calculi/PairStackB"]
HL_STEPS = 20        # a contracted map's numbers can grow by a constant factor a step, so its tapes soon do not fit
# names that suggest a rule covers many steps at once; these are tried first
FAST = re.compile(r"drain|loop|block|walk|sweep|run|jump|iter|peel|pow|many|star|full|aux", re.I)


# ---- reading Lean text ----

START = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|local|scoped|partial|unsafe)\s+)*"
    r"(def|abbrev|inductive|structure|instance|theorem|lemma|notation|macro|infixr?|infixl|open|namespace|end|section|"
    r"variable|set_option|omit|attribute|import|module|macro_rules|syntax|elab|example|alias|export|mutual|deriving|"
    r"universe)\b")
CLOSE = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}


def strip(t):
    """no comments; every universe is Type"""
    t = re.sub(r"\bType(?:\*|\s+(?:[u-z][₀-₉]*|\*|_)(?!\w))", "Type", t)
    t = re.sub(r"^universe.*$", "", t, flags=re.M)
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    return re.sub(r"--[^\n]*", "", t)


def blocks(t):
    """the top-level commands of a file"""
    t = re.sub(r"(?<![\w.])@?List\.rec\b(?=\s+[^(`\s]|\s+\()", "dmListRec", strip(t))
    out, cur = [], []
    for ln in t.split("\n"):
        if ln and not ln[0].isspace() and (START.match(ln) or ln.startswith("@[")):
            lone_attribute = len(cur) == 1 and cur[0].startswith("@[") and not START.match(cur[0])
            if cur and not lone_attribute:
                out.append("\n".join(cur))
                cur = []
        cur.append(ln)
    if cur:
        out.append("\n".join(cur))
    return [b.strip("\n") for b in out if b.strip()]


def balanced(s, i):
    """index just past the bracket that closes the one at s[i]"""
    st = []
    for j in range(i, len(s)):
        c = s[j]
        if c in CLOSE:
            st.append(CLOSE[c])
        elif st and c == st[-1]:
            st.pop()
            if not st:
                return j + 1
    return len(s)


def top(s, sub):
    """index of sub outside every bracket, or -1"""
    d = 0
    for i, c in enumerate(s):
        if c in "([{⟨⦃":
            d += 1
        elif c in ")]}⟩⦄":
            d -= 1
        if d == 0 and s.startswith(sub, i):
            return i
    return -1


def split_binders(s):
    s, bs = s.lstrip(), []
    while s and s[0] in "({[⦃":
        j = balanced(s, 0)
        bs.append(s[:j])
        s = s[j:].lstrip()
    return bs, s


def split_top(s, sep):
    out = []
    while True:
        i = top(s, sep)
        if i < 0:
            return out + [s.strip()]
        out.append(s[:i].strip())
        s = s[i + len(sep):]


def atoms(s):
    """an application's head and arguments"""
    s, out, i = s.strip(), [], 0
    while i < len(s):
        if s[i].isspace():
            i += 1
            continue
        if s[i] in "([{⟨":
            j = balanced(s, i)
            while j < len(s) and not s[j].isspace():
                j += 1
        else:
            j = i
            while j < len(s) and not s[j].isspace() and s[j] not in "([":
                j += 1
        j = max(j, i + 1)
        out.append(s[i:j])
        i = j
    return out


def unparen(s):
    s = s.strip()
    while s.startswith("(") and balanced(s, 0) == len(s) and top(s[1:-1], ",") < 0:
        s = s[1:-1].strip()
        m = top(s, " : ")
        if m >= 0:
            s = s[:m].strip()
    return s


def idents(s):
    return set(re.findall(r"[A-Za-z_α-ωΑ-Ω][\w'₀-₉]*", s))


def clean(b):
    """a command without attributes and modifiers"""
    b = b.lstrip()
    for _ in range(2):
        b = re.sub(r"^@\[[^\]]*\]\s*", "", b)
        b = re.sub(r"^(?:(?:private|noncomputable|protected|public|local|scoped)\s+)+", "", b)
    return b


def with_repr(b):
    """inductive types and structures get a Repr instance (the state is printed), unless they hold functions"""
    if not re.match(r"(inductive|structure)", b):
        return b
    if "deriving" in b:
        def keep(m):
            k = [x.strip() for x in m.group(1).split(",")
                 if x.strip() in ("DecidableEq", "Repr", "BEq", "Inhabited", "Hashable")]
            return "deriving " + ", ".join(k + ([] if "Repr" in k else ["Repr"]))
        return re.sub(r"deriving\s+([\w, ]+)", keep, b)
    b = b.rstrip()
    fields = re.sub(r"Fin \w+ → (?:ℕ|Nat)", "", b.split("where", 1)[-1])
    functions = ("→" in fields and b.startswith("structure")) or "Dfa" in b or re.search(r"\([^()]*:[^()]*→", b)
    return b if functions else b + "\nderiving Repr"


def read(files, drop=()):
    """(definitions [(name, text)], {configuration function: argument types}, theorems) of some files"""
    defs, cfgs, thms, seen = [], {}, [], set()
    for f in files:
        with open(f) as h:
            for b in blocks(h.read()):
                c = clean(b)
                m = re.match(r"(\w+)\b", c)
                k = m.group(1) if m else ""
                if k in ("theorem", "lemma"):
                    thms.append(c)
                elif k == "notation" and "zB" not in c:
                    defs.append(("", c))
                elif k in ("def", "abbrev", "inductive", "structure", "instance"):
                    nm = re.match(r"\w+\s+([^\s:({\[]+)", c)
                    nm = nm.group(1) if nm else ""
                    head = c.split(":=")[0] if k != "inductive" else ""
                    if nm in ("machine", "target", "target_tm") or (nm and nm in seen) or nm in drop or \
                            re.search(r"\bProp\b", head) or "Machine (" in head or "load_rle" in c:
                        continue
                    seen.add(nm)
                    defs.append((nm, with_repr(c)))
                    if k in ("def", "abbrev"):
                        a = cfg_args(c)
                        if a is not None:
                            cfgs[nm] = a
    return defs, cfgs, thms


def cfg_args(c):
    """argument types of a definition that returns a tape configuration, else None"""
    bs, rest = split_binders(c[re.match(r"\w+\s+\S+?(?=[\s:({\[]|$)", c).end():])
    if not rest.startswith(":"):
        return None
    ends = [x for x in (top(rest[1:], s) for s in (":=", "\n  |", "\n|")) if x >= 0]
    parts = split_top(rest[1:1 + min(ends or [len(rest)])], "→")
    if not re.match(r"\(?\s*Cfg\b", parts[-1]) and parts[-1] not in ("ZCfg", "BCfg", "TCfg"):
        return None
    a = []
    for x in bs:
        if x[0] != "(":
            return None
        i = top(x[1:-1], ":")
        a += [x[2 + i:-1].strip()] * len(x[1:1 + i].split())
    return a + parts[:-1]


# ---- reading rules out of theorem statements ----

ARROW = re.compile(r"\[\s*[A-Za-z][\w'.₀-₉]*\s*\]\s*⊢([⁺*])")
RELATION = re.compile(r"⊢[⁺*]|ReachesPlus|ReachesStar|Reaches\b|ReachesIn|StepsTo|⊢\^|multiStep")


def statements(files):
    """(name, binders, statement, file) of every theorem about the machine's run"""
    out = []
    for f in files:
        with open(f) as h:
            for b in blocks(h.read()):
                c = clean(b)
                m = re.match(r"(?:theorem|lemma)\s+([^\s:({\[]+)", c)
                if not m:
                    continue
                bs, rest = split_binders(c[m.end():])
                if not rest.startswith(":"):
                    continue
                e = top(rest[1:], ":=")
                st = re.sub(r"\s+", " ", rest[1:1 + e] if e >= 0 else rest[1:]).strip()
                if RELATION.search(st):
                    out.append((m.group(1), re.sub(r"\s+", " ", " ".join(bs)), st, f))
    return out


def arrows(c):
    """`ReachesPlus tm a b` written as `(a [tm]⊢⁺ b)`"""
    while True:
        m = re.search(r"\bReachesPlus\s+([A-Za-z][\w.₀-₉]*)\s+(?=[(])", c)
        if not m:
            return c
        i = m.end()
        j = k = balanced(c, i)
        while k < len(c) and c[k].isspace():
            k += 1
        if k < len(c) and c[k] == "(":
            e = balanced(c, k)
        else:
            d, e = 0, k
            while e < len(c):
                if c[e] in "([⟨{":
                    d += 1
                elif c[e] in ")]⟩}":
                    if d == 0:
                        break
                    d -= 1
                elif d == 0 and (c[e] in "∧→" or c.startswith(":=", e)):
                    break
                e += 1
        c = c[:m.start()] + "(" + c[i:j] + " [" + m.group(1) + "]⊢⁺ " + c[k:e] + ")" + c[e:]


SIDE = re.compile(r"[=<>≤≥≠∣]|\bEven\b|\bOdd\b|¬|∧|∨|∈|\bValid\w*|\bvalid\w*")


def parse_rule(thm):
    """a theorem `... : l [tm]⊢⁺ r` as a dict, or None"""
    name = re.match(r"\w+\s+([^\s:({\[]+)", thm)
    thm = arrows(thm)
    bs, rest = split_binders(thm[name.end():])
    if not rest.startswith(":"):
        return None
    e = top(rest[1:], ":=")
    st = rest[1:1 + e].strip() if e >= 0 else rest[1:].strip()
    if not ARROW.search(st):
        return None
    hyp = []

    def binder(b):
        i = top(b[1:-1], ":")
        ty = re.sub(r"\s*:=.*", "", b[1:-1][i + 1:].strip())
        if i >= 0 and SIDE.search(ty):
            hyp.append(ty)

    for b in bs:
        if b[0] in "({⦃":
            binder(b)
    halts = "isNone" in st or re.search(r"cfg_?[hH]alt|haltCfg", st) is not None
    while True:                                      # peel quantifiers and premises
        st = st.strip()
        if st.startswith("∀"):
            i = top(st, ",")
            inner = st[1:i]
            for b in split_binders(inner)[0] or ["(" + inner + ")"]:
                binder(b)
            st = st[i + 1:]
            continue
        i, a = top(st, "→"), ARROW.search(st)
        if i >= 0 and a and i < a.start():
            hyp.append(st[:i].strip())
            st = st[i + 1:]
            continue
        break
    exists = []
    if st.startswith("∃"):
        i = top(st, ",")
        exists = re.sub(r":[^)]*", "", st[1:i]).replace("(", " ").replace(")", " ").split()
        st = st[i + 1:].strip()
    i = top(st, "∧")
    if i >= 0:
        st = st[:i].strip()
    for _ in range(4):
        if st.startswith("(") and balanced(st, 0) == len(st):
            st = st[1:-1].strip()
    for a in ARROW.finditer(st):
        before = st[:a.start()]
        if sum(before.count(x) for x in "([{⟨") == sum(before.count(x) for x in ")]}⟩"):
            return {"name": name.group(1), "hyp": hyp, "l": unparen(before), "r": unparen(st[a.end():]),
                    "kind": a.group(1), "halts": halts, "exists": exists, "text": thm}
    return None


def start_rules(thms, cfgs):
    """[(configuration function, arguments, is it about target_tm)] of the theorems that the blank tape reaches it"""
    out = []
    for t in thms:
        r = parse_rule(t)
        if not r or not re.match(r"(Turing\.)?init\b|default\b.*\{\{", r["l"]):
            continue
        right = r["r"]
        if r["exists"]:                              # take the witness from the proof's `refine ⟨w, ...⟩`
            m = re.search(r"(?:refine|exact)\s+⟨", r["text"])
            if not m:
                continue
            ws = split_top(r["text"][m.end():balanced(r["text"], m.end() - 1) - 1], ",")
            if len(ws) <= len(r["exists"]):
                continue
            for v, w in zip(r["exists"], ws):
                right = re.sub(r"(?<![\w'.])" + re.escape(v) + r"(?![\w'])", lambda _: "(" + w + ")", right)
            right = unparen(right)
        a = atoms(right)
        if a and a[0] in cfgs and len(a) - 1 == len(cfgs[a[0]]):
            out.append((a[0], a[1:], bool(re.search(r"\[\s*(target|machine)", t.split(":=")[0])), bool(r["exists"])))
    return out


# ---- writing the program ----

class Extractor:
    def __init__(self, src):
        self.src = src
        files = [os.path.join(src, "dm", "BusyBeaver", f + ".lean") for f in SHARED]
        self.shared = [(n, self.concrete(n, d)) for n, d in read(files)[0]]
        with open(os.path.join(HERE, "prelude.lean")) as f:
            self.prelude = f.read()

    @staticmethod
    def concrete(name, d):
        """the segmented encoders, written for Fin 2 and Fin 6 (the prelude's tape view is not polymorphic)"""
        if name in ("evalSegModeSpec", "evalSegCfg", "evalPairCfg"):
            d = re.sub(r"\{Γ Λ( [^:}]*)?: Type\}",
                       lambda m: "{" + m.group(1) + ": Type}" if (m.group(1) or "").strip() else "", d)
            d = d.replace("[Inhabited Γ] [OfNat Γ 0]", "").replace("Γ", "(Fin 2)").replace("Λ", "(Fin 6)")
        return d

    def used_shared(self, defs):
        have = {n for n, _ in defs if n} | {"init", "step", "Cfg", "applyView", "HalfTapeView", ""}
        need = idents("\n".join(d for _, d in defs))
        sel, more = set(), True
        while more:
            more = False
            for n, d in self.shared:
                if n not in have and (n in need or n.split(".")[-1] in need) and not re.search(r"\bProp\b", d):
                    have.add(n)
                    sel.add(n)
                    need |= idents(d)
                    more = True
        return [(n, d) for n, d in self.shared if n in sel]

    def program(self, files, fn, choice=0, no_defs=(), no_rules=()):
        """the Lean text up to dmStart, dmStep, dmStr, dmWid. fn: name of DeepMind's step function, or None to use the
        rules. choice: which of several start theorems. no_defs, no_rules: names left out because Lean refused them."""
        defs, cfgs, thms = read(files, no_defs)
        parts = self.from_map(defs, cfgs, thms, fn, choice) if fn else self.from_rules(defs, cfgs, thms, no_rules)
        names = {n for n, _ in defs}
        states = "\n".join(f"abbrev {c} : Fin 6 := {i}" for i, c in enumerate("ABCDEF") if c not in names)
        states += "\nnamespace SixState\n" + "\n".join(
            f"abbrev {c} : Fin 6 := {i}" for i, c in enumerate("ABCDEF")) + "\nend SixState"
        return "\n\n".join([self.prelude, states, prune(self.used_shared(defs) + defs, "\n".join(parts))] + parts)

    @staticmethod
    def from_map(defs, cfgs, thms, fn, choice):
        names = {n for n, _ in defs}
        high = fn == "highLevelNext"
        first = lambda xs, ys: next((x for x in xs if x in ys), None)  # noqa: E731
        start = first((["highLevelStart"] if high else []) + ["s₀", "s0", "startState", "start"], names)
        enc = first((["highLevelEncode"] if high else []) +
                    ["evalCfg", "encode", "evalStackCfg", "evalTransducerCfg", "evalWordRunCfg"], cfgs)
        if fn not in ("highLevelNext", "next") or not start:
            st = [s for s in start_rules(thms, cfgs) if s[1] and s[0] != "highLevelEncode" and not s[3]]
            st.sort(key=lambda s: not s[2])
            if st:
                enc, a = st[min(choice, len(st) - 1)][:2]
                start = a[0] if len(a) == 1 else "((" + ", ".join(a) + ") : " + " × ".join(
                    "(" + x + ")" for x in cfgs[enc]) + ")"
        if not start:
            raise ValueError("no start")
        d = dict(defs)[fn]
        bs, rest = split_binders(re.sub(r"^\w+\s+\S+?(?=[\s:({\[]|$)", "", d, count=1))
        n = sum(len(b[1:top(b[1:-1], ":") + 1].split()) for b in bs if b[0] == "(")
        n += re.match(r":\s*(.*?)(:=|\n\s*\||$)", rest, re.S).group(1).count("→")

        def app(f, k):
            return f + " " + ("s" if k == 1 else " ".join(["s.1"] + ["s" + ".2" * i + ".1" for i in range(1, k - 1)]
                                                           + ["s" + ".2" * (k - 1)]))
        shown = app(enc, len(cfgs[enc])) if enc else None
        return [f"def dmStart := {start}\n"
                f"def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := {app(fn, n)}\n"
                f"def dmStr (s : type_of% dmStart) : String := " + (f"cfgStr ({shown})" if enc else '""') + "\n"
                f"def dmWid (s : type_of% dmStart) : Nat := " + (f"cfgWid ({shown})" if enc else "0")]

    @staticmethod
    def from_rules(defs, cfgs, thms, no_rules):
        names = {n for n, _ in defs}
        ini = start_rules(thms, cfgs)
        if not ini:
            ini = [(q, ["s₀"], True, False) for q in ("evalCfg", "encode", "evalStackCfg")
                   if "s₀" in names and len(cfgs.get(q, ())) == 1]
        if not ini:
            raise ValueError("no start rule")
        good = []
        for t in thms:
            r = parse_rule(t)
            if not r or r["name"] in no_rules or re.match(r"(Turing\.)?init\b|default\b.*\{\{", r["l"]):
                continue
            a, b = atoms(r["l"]), atoms(r["r"])
            if not a or a[0] not in cfgs or len(a) - 1 != len(cfgs[a[0]]):
                continue
            if r["halts"] or not b or b[0] not in cfgs:
                if r["halts"] and not re.search("closed|valid|Valid|orbit", r["name"]):
                    good.append((r, a, None))
            elif len(b) - 1 == len(cfgs[b[0]]) and r["kind"] == "⁺":
                good.append((r, a, b))
        good.sort(key=lambda g: 0 if g[2] and FAST.search(g[0]["name"]) else 1)
        good = [g for g in good if not re.search("[∃∀]", " ".join(g[0]["hyp"]))]
        if not good:
            raise ValueError("no usable rules")
        used = sorted({g[1][0] for g in good} | {g[2][0] for g in good if g[2]} | {ini[0][0]})
        con = {u: "." + re.sub(r"[^A-Za-z0-9_]", "_", u) for u in used}
        var = {u: " ".join(f"a{i}" for i in range(len(cfgs[u]))) for u in used}
        out = ["inductive DMSt where\n" + "\n".join(
            f"  | {con[u][1:]} " + " ".join(f"(a{i} : {t})" for i, t in enumerate(cfgs[u])) for u in used)
            + "\nderiving Repr"]
        for k, (r, a, b) in enumerate(good):
            rhs = "some none" if b is None else f"some (some ({con[b[0]]} {' '.join(b[1:])}))"
            bound = idents(" ".join(a[1:]))
            for h in reversed(r["hyp"]):
                m = re.fullmatch(r"(.*\S)\s*=\s*(?:some|\.some)\s+(\(.*\)|⟨.*⟩|[\w'₀-₉]+)", h, re.S)
                if m and not idents(m.group(2)) & bound:       # `f x = some y` defines y
                    rhs = f"match {m.group(1)} with | some {m.group(2)} => ({rhs}) | none => none"
                elif not re.match(r"\s*\(?\s*(\w*[Vv]alid\w*|Norm\w*|\w*Inv\w*|\w*WF\w*|WellFormed\w*)\b", h):
                    rhs = f"if {h} then ({rhs}) else none"     # invariants of the run are not tested
            out.append(f"-- R:{r['name']}\ndef dmR{k} : DMSt → Option (Option DMSt)\n"
                       f"  | {con[a[0]]} {' '.join(a[1:])} => {rhs}\n  | _ => none")
        tape = re.compile(r"\(?\s*(?:Turing\.)?(?:ListBlank \(Fin 2\)|zB|LB|ZTape|ListBlank Γ)\s*\)?")
        out.append("def dmPad : DMSt → DMSt\n" + "\n".join(
            f"  | {con[u]} {var[u]} => {con[u]} " + " ".join(
                f"(padZ a{i})" if tape.fullmatch(t.strip()) else f"a{i}" for i, t in enumerate(cfgs[u])) for u in used))
        out.append("def dmStep0 (s : DMSt) : Option (Option DMSt) :=\n  " + " <|> ".join(
            f"dmR{k} s" for k in range(len(good))))
        out.append(f"def dmStart : DMSt := {con[ini[0][0]]} " + " ".join(ini[0][1]))
        out.append("def dmStep (s : DMSt) : Option DMSt := match dmStep0 (dmPad s) with | some r => r | none => none")
        out.append("def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)\n" + "\n".join(
            f"  | {con[u]} {var[u]} => {u} {var[u]}" for u in used))
        out.append("def dmStr (s : DMSt) : String := cfgStr (dmCfg s)\ndef dmWid (s : DMSt) : Nat := cfgWid (dmCfg s)")
        return out


def prune(defs, tail):
    """the definitions the program needs, in their order"""
    where = {}
    for k, (n, _) in enumerate(defs):
        where.setdefault(n.split(".")[-1], []).append(k)
    keep, todo = set(), [tail]
    while todo:
        for i in idents(todo.pop()):
            for k in where.get(i, ()):
                if k not in keep:
                    keep.add(k)
                    todo.append(defs[k][1])
        if not todo:                                 # instances, notations and dotted functions of kept types
            names = {defs[k][0] for k in keep}
            for k, (n, d) in enumerate(defs):
                if k not in keep and (not n or d.startswith("instance") or ("." in n and n.split(".")[0] in names)) \
                        and (d.startswith("notation") or idents(d) & names):
                    keep.add(k)
                    todo.append(d)
    return "\n\n".join(defs[k][1] for k in sorted(keep))


# ---- one machine ----

def files_of(src, m, deepmind):
    """the machine's reduction files, main theorem file first (deepmind: sources.json's entry)"""
    fs = sorted((f for f in deepmind if "Accelerations" in f["path"]),
                key=lambda f: (list(SOURCES).index(f["dir"]), f["path"].endswith("/Proof.lean"), f["path"]))
    return [f for i, f in enumerate(fs) if f not in fs[:i]]


HEAD = """/-
Runnable copy of DeepMind's macro steps for {m}.

Adapted from google-deepmind/cryptids:
{files}
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

{what}
Nothing here is a proof. tools/outside/check_maps.py compares the decoded tapes with the machine's own run.

  lean dm_map.lean                                       print the first tapes: state left|head|right (left read outwards)
  lean -c m.c dm_map.lean && leanc -O2 -o m m.c && ./m 60    native run from the start for 60 seconds
-/
"""
WHAT_MAP = """The step function is DeepMind's own `{fn}` (one call is one macro step); the start and the decoding are theirs too."""
WHAT_RULES = """DeepMind's file proves its rules one theorem at a time and has no step function. Each `dmR` below is one of those
theorems read as a rewriting rule; the first that applies is used. Rules that could not be turned into code are left out."""


def write(ex, m, entry, files):
    text = ex.program([os.path.join(ex.src, f["dir"], f["path"]) for f in files], entry["fn"], entry.get("choice", 0),
                      set(entry.get("no_defs", [])), set(entry.get("no_rules", [])))
    head = HEAD.format(m=m, files="\n".join(f"  {f['path']}\n    ({f['ref']}, commit {f['commit']})" for f in files),
                       what=WHAT_MAP.format(fn=entry["fn"]) if entry["fn"] else WHAT_RULES)
    with open(os.path.join(HERE, "main.lean")) as f:
        tail = f.read().replace("@STEPS@", str(HL_STEPS if entry["fn"] == "highLevelNext" else 500))
    return head + re.sub(r"\n{3,}", "\n\n", text) + "\n\n" + tail


def folder(m):
    sys.path.insert(0, os.path.join(REPO, "holdouts"))
    import gen
    return os.path.join(REPO, gen.STUDIED[m]) if m in gen.STUDIED else os.path.join(REPO, "holdouts", m)


def attempt(ex, m, files, fn, choice):
    """find by trial which definitions and rules Lean refuses; returns (entry, text) or None"""
    entry = {"fn": fn, "choice": choice, "no_defs": [], "no_rules": []}
    for _ in range(8):
        try:
            text = write(ex, m, entry, files)
        except (ValueError, KeyError):
            return None
        o = subprocess.run([LEAN, "--stdin"], input=text, capture_output=True, text=True, timeout=120).stdout
        bad = [int(x) for x in re.findall(r"^<stdin>:(\d+):\d+: error", o, re.M)]
        if not bad:
            return entry, text
        lines, before = text.split("\n"), json.dumps(entry)
        for ln in bad:
            i = ln - 1
            while i > 0 and not re.match(r"(def|abbrev|inductive|structure|instance|-- R:|notation)", lines[i]):
                i -= 1
            if lines[i].startswith("def dmR"):
                entry["no_rules"] = sorted({*entry["no_rules"], lines[i - 1][5:]})
            else:
                nm = re.match(r"\w+\s+([^\s:({\[]+)", lines[i])
                if nm and not nm.group(1).startswith(("dm", "DMSt")):
                    entry["no_defs"] = sorted({*entry["no_defs"], nm.group(1)})
        if json.dumps(entry) == before:
            return None
    return None


def main(argv):
    src, new = argv[0], "--new" in argv
    with open(os.path.join(HERE, "maps.json")) as f:
        maps = json.load(f)["machines"]
    with open(os.path.join(HERE, "sources.json")) as f:
        deepmind = json.load(f)["deepmind"]
    ex = Extractor(src)
    for m in (a for a in argv[1:] if a != "--new"):
        files = files_of(src, m, deepmind.get(m, []))
        if new:
            names = {n for n, _ in read([os.path.join(src, f["dir"], f["path"]) for f in files])[0]}
            tries = [f for f in ("highLevelNext", "next", "stepMacro", "stepStack") if f in names] + [None]
            got = next(filter(None, (attempt(ex, m, files, fn, 0) for fn in tries)), None)
            if not got:
                print(m, "no program found")
                continue
            print(m, "add to maps.json after check_maps.py:", json.dumps(got[0], ensure_ascii=False))
            text = got[1]
        else:
            text = write(ex, m, maps[m], files)
        d = os.path.join(folder(m), "outside")
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, "dm_map.lean"), "w") as f:
            f.write(text)


if __name__ == "__main__":
    main(sys.argv[1:])
