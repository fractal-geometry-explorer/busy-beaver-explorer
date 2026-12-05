"""What happens where two units meet: a table of symbolic rules, one per kind of left turn, for
1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC.

A *frame* is the configuration right after a left turn (the step E0 -> 1LA: the head in state A, about to move
right) or right after a phase jump of `c/macro.c`.  The tape is written as runs of 0s (`Z n`), 1s (`O n`) and
pairs 10 (`T n`) in a canonical form (`canon`): the pairs are the maximal stretches `(10)^n` with n >= 2, the rest
runs of equal cells.

A *rule* (a case of the table) is a pattern on the runs nearest the head and what the tape becomes at the next left
turn.  In a pattern a run is either an exact length (1 to 3) or a variable length: `T n` with n >= 4, and `Z n`,
`O n` with n >= 4 of a fixed parity; the rest of each side is any tape (or blank tape, when the pattern says so).
Each rule is found by a symbolic run of `bbtools.symtm` from the pattern and proved in Lean for every value of the
variables and every tape around them (`lean/Meet.lean`, written by `lean` below, kernel only).

Commands (from the repository root):

    python3 holdouts/<M>/py/meet.py fit =5000000000000000000000000000000000000   # extend the table with the run
                                    # to 5e36 steps (40 s); writes py/meet_table.json and py/meet_sigs.json
    python3 holdouts/<M>/py/meet.py check 36    # every frame to 10^36 steps matches a rule of the table
    python3 holdouts/<M>/py/meet.py lean        # write lean/Meet.lean from py/meet_table.json
    python3 holdouts/<M>/py/meet.py show        # print the table

`fit` and `check` use `c/macro.c` (built to /tmp/macro154944) with its option `sig`: it computes each frame's
*signature* (the kinds and length classes of the 10 runs nearest the head on each side), which is all a rule's
pattern looks at, and prints one frame per new signature; Python matches those.  Every frame not followed by a
phase jump must match a rule.
The frames at which a jump starts are covered by `phase_gap` and `phase_ones` (`lean/Levels.lean`), so together
every move of the run is an instance of a theorem.  The rules are proved; that the table has a rule for every
frame of the run is checked by this program, not by Lean.
"""
import collections
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "../../..")
sys.path.insert(0, os.path.join(ROOT, "tools/py"))
from bbtools import symtm                                  # noqa: E402
from bbtools.symtm import Config, Rep, Ctx, Blank, Lin     # noqa: E402
from bbtools.machine import Machine                        # noqa: E402

M = "1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC"
m = Machine.parse(M)
TABLE = os.path.join(HERE, "meet_table.json")
LEAN = os.path.join(HERE, "../lean/Meet.lean")
MACRO = "/tmp/macro154944"
T0 = 4          # run lengths >= T0 are variables
BIT = {'Z': 0, 'O': 1}
WORD = {'Z': (0,), 'O': (1,), 'T': (1, 0)}


# ---------------------------------------------------------------- canonical runs
def canon(runs):
    """The canonical run list (left to right) of a stretch of tape given as runs ('Z'|'O'|'T', n)."""
    toks = []          # ('s', b) a single cell, ('b', b, n) the inside of a long run, ('t', n) a long (10)^n
    for k, n in runs:
        if n <= 0:
            continue
        if k == 'T':
            if n <= 2:
                toks += [('s', 1), ('s', 0)] * n
            else:
                toks.append(('t', n))
        else:
            b = BIT[k]
            toks += [('s', b)] * n if n <= 2 else [('s', b), ('b', b, n - 2), ('s', b)]
    out, reg = [], []

    def first(t):
        return 1 if t[0] == 't' else t[1]

    def last(t):
        return 0 if t[0] == 't' else t[1]

    def flush():                       # a maximal alternating stretch: its (10)^k part, if k >= 2, is a T run
        if not reg:
            return
        nb = sum(1 if t[0] == 's' else 2 * t[1] for t in reg)
        f, l = first(reg[0]), last(reg[-1])
        s = 0 if f == 1 else 1
        k = ((nb if l == 0 else nb - 1) - s) // 2
        if k >= 2:
            if s:
                out.append(('s', 0))
            out.append(('t', k))
            if l == 1:
                out.append(('s', 1))
        else:
            for t in reg:
                out.extend([t] if t[0] == 's' else [('s', 1), ('s', 0)] * t[1])
        reg.clear()
    for t in toks:
        if t[0] == 'b':
            flush()
            out.append(t)
            continue
        if reg and last(reg[-1]) == first(t):
            flush()
        reg.append(t)
    flush()
    res = []
    for t in out:
        if t[0] == 't':
            res.append(['T', t[1]])
            continue
        k = 'O' if t[1] == 1 else 'Z'
        n = 1 if t[0] == 's' else t[2]
        if res and res[-1][0] == k:
            res[-1][1] += n
        else:
            res.append([k, n])
    return [tuple(r) for r in res]


def parse_frame(line):
    """A line `F step j L ... R ...` of `macro emit` -> (step, j, (L, lend), (R, rend)), both sides canonical and
    left to right, the head on the first cell of R."""
    p = line.split()
    step, j = int(p[1]), int(p[2])
    i, r = p.index('L'), p.index('R')
    lend, rend = p[i + 1] == '|', p[-1] == '|'
    L = [(t[0], int(t[1:])) for t in p[i + 2:r]]
    R = [(t[0], int(t[1:])) for t in p[r + 1:-1]]
    hb = 0
    if L:
        k, n = L[-1]
        if k == 'T':
            L = L[:-1] + ([('T', n - 1)] if n > 1 else []) + [('O', 1)]
        else:
            hb = BIT[k]
            L = L[:-1] + ([(k, n - 1)] if n > 1 else [])
    L, R = canon(L), canon([('O' if hb else 'Z', 1)] + R)
    if lend:
        while L and L[0][0] == 'Z':
            L = L[1:]
    if rend:
        while len(R) > 1 and R[-1][0] == 'Z':
            R = R[:-1]
    return step, j, (L, lend), (R, rend)


def build_macro():
    src = os.path.join(HERE, "../c/macro.c")
    if not os.path.exists(MACRO) or os.path.getmtime(MACRO) < os.path.getmtime(src):
        subprocess.check_call(["gcc", "-O2", "-o", MACRO, src])


def _cls(k, n):
    return str(n) if n < 4 else ('L' if k == 'T' else ('o' if n % 2 else 'e'))


def signature(L, lend, R, rend):
    """The signature `c/macro.c` computes (see `signature` there): kinds and length classes of the 10 runs nearest
    the head on each side, `|` where a side ends."""
    s = 'L' + ''.join(k + _cls(k, n) for k, n in L[::-1][:10]) + ('|' if lend and len(L) <= 10 else '')
    return s + 'R' + ''.join(k + _cls(k, n) for k, n in R[:10]) + ('|' if rend and len(R) <= 10 else '')


def new_frames(steps, known):
    """Run c/macro.c to `steps` (a power of ten as '36', or '=N'); yields (signature, frame) for each frame without a
    phase jump whose signature is not in `known` (once per signature), then ('counts', {signature: frames},
    total frames, the last line of the run)."""
    build_macro()
    fn = "/tmp/meet154944_sigs.txt"
    with open(fn, "w") as f:
        f.write("\n".join(sorted(known)) + "\n")
    p = subprocess.Popen([MACRO, steps, "sig", fn], stdout=subprocess.PIPE, text=True)
    counts, total, last = {}, None, None
    for line in p.stdout:
        if line.startswith("S "):
            sig, rest = line[2:].split(" ", 1)
            f = parse_frame(rest)
            if signature(*f[2], *f[3]) != sig:
                raise SystemExit(f"signature mismatch at step {f[0]}: C {sig}, Python {signature(*f[2], *f[3])}")
            yield sig, f
        elif line.startswith("C "):
            _, sig, n = line.split()
            counts[sig] = int(n)
        elif line.startswith("frames "):
            total = int(line.split()[1])
        elif line.startswith("no halt") or line.startswith("HALT"):
            last = line.strip()
    p.wait()
    yield "counts", (counts, total, last)


# ---------------------------------------------------------------- rules
class Case:
    """A rule: lp, rp the patterns of the runs left of the head (left to right) and from the head on; each entry
    (kind, 'lit', n) or (kind, 'var', base, par, name): a length base + par*name.  le, re: the side is exactly the
    pattern (blank tape beyond).  start, fin: the symtm configurations; steps: a linear expression."""

    def to_json(self):
        return dict(id=self.id, lp=self.lp, rp=self.rp, le=self.le, re=self.re, start=repr(self.start),
                    end=repr(self.fin), steps=repr(self.fin.steps), hits=self.hits, first=str(self.first))

    @staticmethod
    def from_json(d):
        c = Case()
        c.id, c.le, c.re, c.hits, c.first = d['id'], d['le'], d['re'], d['hits'], int(d['first'])
        c.lp, c.rp = [tuple(p) for p in d['lp']], [tuple(p) for p in d['rp']]
        c.start, c.fin = Config.parse(d['start']), Config.parse(d['end'])
        c.fin.steps = symtm.parse_lin(d['steps'])
        return c


def _run_tokens(kind, n, par, name, side):
    w = WORD[kind]
    if name is None:
        return list(w) * n
    rep = Rep(w * par, Lin(name) + n // par)
    lit = list(w) * (n % par)
    return ([rep] + lit) if side == 'L' else (lit + [rep])


def _pattern(L, lend, R, rend, wl, wr, extra):
    lp, rp, ltoks, rtoks, vmap = [], [], [], [], {}

    def one(side, i, k, n, pl, toks):
        par = 1 if k == 'T' else 2
        e = extra.get((side, i), 0)
        if n < T0 or e == 'lit' or n < T0 + e:
            pl.append((k, 'lit', n))
            toks += _run_tokens(k, n, 0, None, side)
            return
        base = T0 + e + (n - T0 - e) % par
        v = f"v{len(vmap)}"
        vmap[v] = (side, i)
        pl.append((k, 'var', base, par, v))
        toks += _run_tokens(k, base, par, v, side)
    for i, (k, n) in enumerate(L[len(L) - wl:] if wl else []):
        one('L', wl - 1 - i, k, n, lp, ltoks)
    for i, (k, n) in enumerate(R[:wr]):
        one('R', i, k, n, rp, rtoks)
    le, re_ = lend and wl == len(L), rend and wr == len(R)
    cfg = Config([Blank() if le else Ctx('L')] + ltoks, 0, rtoks + [Blank() if re_ else Ctx('R')])
    return lp, rp, le, re_, cfg, vmap


def _is_e0(c):
    if c.state != 4:
        return False
    c = c.copy()
    return symtm._unroll_front(c.right) == 0


def symrun(cfg):
    """Symbolic run from a frame pattern to the configuration after the next left turn."""
    trace = []

    def stop(c):
        return bool(trace) and trace[-1][0] == 'step' and _is_e0(trace[-1][1])
    return symtm.run(m, cfg.copy(), stop, max_moves=3000, trace=trace, rotate=True)


def build_case(L, lend, R, rend):
    """The rule for a frame: the window grows until the run does not touch the tapes beyond it; a variable whose
    value the run needs to know (`NeedSplit`) gets more exact cells."""
    wl, wr, extra = min(1, len(L)), min(2, len(R)), {}
    for _ in range(80):
        lp, rp, le, re_, cfg, vmap = _pattern(L, lend, R, rend, wl, wr, extra)
        try:
            fin = symrun(cfg)
        except symtm.TouchContext as e:
            s = str(e)
            if s == 'L' and wl < len(L):
                wl += 1
                continue
            if s == 'R' and wr < len(R):
                wr += 1
                continue
            return None, f'touch {s}'
        except symtm.NeedSplit as e:
            for v in e.args[0].n.vars():
                side, i = key = vmap[v]
                k = L[len(L) - 1 - i][0] if side == 'L' else R[i][0]
                old = extra.get(key, 0)
                extra[key] = 'lit' if old == 'lit' or old >= 24 else old + (1 if k == 'T' else 2)
            continue
        except symtm.Halted as e:
            return None, f'HALT {e}'
        except RuntimeError as e:
            return None, str(e)
        c = Case()
        c.lp, c.rp, c.le, c.re, c.start, c.fin = lp, rp, le, re_, cfg, fin
        return c, None
    return None, 'window'


def match(case, L, lend, R, rend):
    """Variable values if the frame matches the rule, else None."""
    if len(L) < len(case.lp) or len(R) < len(case.rp):
        return None
    if (case.le and len(L) != len(case.lp)) or (case.re and len(R) != len(case.rp)):
        return None
    vals = {}
    for p, (k, n) in list(zip(case.lp, L[len(L) - len(case.lp):] if case.lp else [])) + list(zip(case.rp, R)):
        if p[0] != k:
            return None
        if p[1] == 'lit':
            if n != p[2]:
                return None
        else:
            if n < p[2] or (n - p[2]) % p[3]:
                return None
            vals[p[4]] = (n - p[2]) // p[3]
    return vals


class Table:
    def __init__(self, cases=()):
        self.cases = []
        self.idx = collections.defaultdict(list)
        for c in cases:
            self.add(c)

    @staticmethod
    def key(L, R):
        return (L[-1][0] if L else '-', R[0][0], min(R[0][1], 3))

    def add(self, c):
        self.cases.append(c)
        self.idx[(c.lp[-1][0] if c.lp else '-', c.rp[0][0], c.rp[0][2] if c.rp[0][1] == 'lit' else 3)].append(c)

    def find(self, L, lend, R, rend):
        for k in {self.key(L, R)} | ({('-',) + self.key(L, R)[1:]} if L else set()):
            for c in self.idx[k]:
                if match(c, L, lend, R, rend) is not None:
                    return c
        return None

    @staticmethod
    def load():
        return Table(Case.from_json(d) for d in json.load(open(TABLE)))

    def save(self):
        json.dump([c.to_json() for c in self.cases], open(TABLE, "w"), indent=0)


# ---------------------------------------------------------------- display
def _lit_runs(bits):
    rs = []
    for b in bits:
        k = 'O' if b else 'Z'
        if rs and rs[-1][0] == k:
            rs[-1][1] += 1
        else:
            rs.append([k, 1])
    return canon([tuple(r) for r in rs])


def _fmt_runs(rs):
    return ' '.join(({'Z': '0', 'O': '1'}[k] if n == 1 else f"{ {'Z': '0', 'O': '1'}[k]}^{n}") if k != 'T'
                    else f"(10)^{n}" for k, n in rs)


def fmt_side(toks):
    out, bits = [], []
    for t in toks:
        if isinstance(t, int):
            bits.append(t)
            continue
        if bits:
            out.append(_fmt_runs(_lit_runs(bits)))
            bits = []
        if isinstance(t, Rep):
            w = ''.join(map(str, t.word))
            out.append(f"({w})^({t.n})" if len(w) > 1 else f"{w}^({t.n})")
        elif isinstance(t, Blank):
            out.append('0^inf')
        else:
            out.append(t.name)
    if bits:
        out.append(_fmt_runs(_lit_runs(bits)))
    return ' '.join(o for o in out if o)


def fmt_cfg(c):
    return f"{fmt_side(c.left)}  {'ABCDEF'[c.state]}>  {fmt_side(c.right)}"


# ---------------------------------------------------------------- commands
SIGS = os.path.join(HERE, "meet_sigs.json")


def _sane(c):
    """The rule depends only on the signature: at most 10 runs per side, exact lengths below 4, variable lengths
    from 4 on (parity for 0s and 1s)."""
    ok = len(c.lp) <= 10 and len(c.rp) <= 10
    for p in c.lp + c.rp:
        if p[1] == 'lit':
            ok &= p[2] < 4
        else:
            ok &= (p[0] == 'T' and (p[2], p[3]) == (4, 1)) or (p[0] != 'T' and (p[2], p[3]) in ((4, 2), (5, 2)))
    return ok


def cmd_fit(steps):
    """Extend the table (py/meet_table.json, if there) with rules for the frames of the run to `steps`."""
    tab = Table.load() if os.path.exists(TABLE) else Table()
    sigs = json.load(open(SIGS)) if os.path.exists(SIGS) else {}
    for c in tab.cases:
        c.hits = 0
    new = 0
    for sig, f in new_frames(steps, set()):
        if sig == "counts":
            counts, total, last = f
            break
        step, _, (L, lend), (R, rend) = f
        c = tab.find(L, lend, R, rend)
        if c is None:
            c, err = build_case(L, lend, R, rend)
            if c is None or match(c, L, lend, R, rend) is None:
                raise SystemExit(f"no rule for the frame at step {step}: {err}")
            if not _sane(c):
                raise SystemExit(f"rule for step {step} needs more than the signature: {c.lp} {c.rp}")
            c.id, c.hits, c.first = len(tab.cases), 0, step
            tab.add(c)
            new += 1
            print(f"new rule {c.id} at step {step}: {fmt_cfg(c.start)}  ->  {fmt_cfg(c.fin)}", flush=True)
        elif sig not in sigs and c.first > step:
            c.first = step
        sigs.setdefault(sig, [c.id, step])
    for sig, n in counts.items():
        tab.cases[sigs[sig][0]].hits += n
    tab.save()
    json.dump(sigs, open(SIGS, "w"), indent=0, sort_keys=True)
    print(last)
    print(f"{total} frames without a phase jump, {len(sigs)} signatures, {len(tab.cases)} rules ({new} new); the "
          f"last new rule first used at step {max(c.first for c in tab.cases)}")


def cmd_check(steps):
    """Every frame of the run to `steps` matches a rule.  The rule a frame matches depends only on its signature
    (`_sane`), so it is enough to match the first frame of each signature; c/macro.c finds them."""
    tab = Table.load()
    for c in tab.cases:
        if not _sane(c):
            raise SystemExit(f"rule {c.id} needs more than the signature")
    nsig = 0
    for sig, f in new_frames(steps, set()):
        if sig == "counts":
            counts, total, last = f
            break
        step, _, (L, lend), (R, rend) = f
        if tab.find(L, lend, R, rend) is None:
            raise SystemExit(f"FAIL: no rule for the frame at step {step}: {L[-8:]} | {R[:8]}")
        nsig += 1
    print(last)
    print(f"OK: all {total} frames without a phase jump ({nsig} signatures) match one of the {len(tab.cases)} rules")


def cmd_lean():
    from bbtools.symframe import prove_framed
    tab = Table.load()
    ths = []
    for c in tab.cases:
        doc = (f"Rule {c.id} (first used at step {c.first}): `{fmt_cfg(c.start)}` reaches "
               f"`{fmt_cfg(c.fin)}`, the next left turn.")
        ths.append(prove_framed(m, f"meet_{c.id:03d}", c.start, c.fin, doc=doc, rotate=True, count_first=True,
                                max_seg=30)[0])
    head = ("The rules of the left turns of " + M + ", written by `py/meet.py lean` from `py/meet_table.json`. "
            "Each one takes the configuration right after a left turn (E0 -> 1LA), described by the runs "
            "nearest the head, to the configuration right after the next left turn, for every value of the "
            "variables and every tape `L`, `R` beyond the runs shown.")
    open(LEAN, "w").write(symtm.rules_file("Machine", "H154944", ths, head))
    print(f"wrote lean/Meet.lean ({len(ths)} theorems)")


def cmd_show():
    tab = Table.load()
    for c in tab.cases:
        print(f"rule {c.id}: used {c.hits} times, first at step {c.first}, {c.fin.steps} steps")
        print(f"      {fmt_cfg(c.start)}")
        print(f"   -> {fmt_cfg(c.fin)}")


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a:
        print(__doc__)
    elif a[0] == "fit":
        cmd_fit(a[1] if len(a) > 1 else "36")
    elif a[0] == "check":
        cmd_check(a[1] if len(a) > 1 else "36")
    elif a[0] == "lean":
        cmd_lean()
    elif a[0] == "show":
        cmd_show()
