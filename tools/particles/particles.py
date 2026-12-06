"""Particle spacetime diagrams from the cycle-level models, one format and one viewer for several families.

A *frame* is the tape at one sample point of a family (a sweep start, a return of the head, a right-end visit),
cut into a background that is not drawn and *particles* (walls, runners, gliders, digits) drawn as coloured bars.
A diagram is a list of frames, one row each, time running down.  Every family has two sources of frames:

  model    the family's own cycle-level model (exact cycle by cycle, fast; it reaches far beyond direct runs)
  machine  a direct run of the machine (tools/particles/psnap.c), cut the same way

`check` runs both from the same start and compares them frame by frame, so a diagram drawn from a model is a
picture of the machine wherever the check reached.

Families (the models are the files named, used as they are):

  glider   G01 mirror pair, returns of the head to the left end    holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/particles.py
  ps1110   the (1110)^n particle system, sweep starts               holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/particle-model/pmc.cpp
  wc4      base-4 wall counters, right-end samples                 holdouts/<machine>/py/digits.py  (SPEC.sweep)
  wc5      base-5 wall counters (0001 background), left-end visits holdouts/1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---/py/vsim.py

usage (from the repository root):
  python3 tools/particles/particles.py list
  python3 tools/particles/particles.py build MACHINE [--source model|machine] [--from STEPS] [--frames N]
                                              [--every K] [--out DIR] [--svg]
  python3 tools/particles/particles.py check MACHINE [--from STEPS] [--frames N]
  python3 tools/particles/particles.py gallery [--out DIR] [--check]       every diagram of pages/holdouts/particles/

`build` writes DIR/<id>.json (the viewer's format, see README.md) and with --svg a static picture DIR/<id>.svg.
"""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
HOLD = os.path.join(REPO, "holdouts")
TMP = tempfile.gettempdir()


# ------------------------------------------------------------------ helpers

def _build(src, exe, cxx=False):
    exe = os.path.join(TMP, exe)
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        cc = ["g++", "-O2", "-std=c++17"] if cxx else ["gcc", "-O2"]
        subprocess.run(cc + ["-o", exe, src], check=True)
    return exe


def _load(name, path, extra_path=None):
    if extra_path and extra_path not in sys.path:
        sys.path.insert(0, extra_path)
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def psnap(machine, steps, state, side, maxones, read="x", every=1, frm=0, maxframes=1000):
    """Sample points of a direct run: list of (steps, head, lo, cells); see psnap.c."""
    exe = _build(os.path.join(HERE, "psnap.c"), "particles_psnap")
    out = subprocess.run([exe, machine, str(int(steps)), state, side, str(maxones), str(read), str(every),
                          str(int(frm)), str(maxframes)], capture_output=True, text=True, check=True).stdout
    res = []
    for line in out.splitlines():
        f = line.split()
        if f[0] in ("END", "HALT", "EDGE"):
            if f[0] != "END":
                res.append((f[0], int(f[1])))
            continue
        res.append((int(f[0]), int(f[1]), int(f[2]), f[3] if len(f) > 3 else ""))
    return res


def frame(t, n, lo, hi, segs, head=None, note=None):
    """segs: list of (x, width, kind, label) in cells."""
    f = dict(t=t, n=n, lo=lo, hi=hi, segs=segs)
    if head is not None:
        f["h"] = head
    if note:
        f["note"] = note
    return f


def blocks_of(cells):
    """1^k 0 blocks of a cell string ending in 0: list of (x, k)."""
    out, x = [], 0
    for m in re.finditer(r"(1*)0", cells):
        out.append((x, len(m.group(1))))
        x = m.end()
    return out


# ------------------------------------------------------------------ family: G01 glider pair

G01 = "1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB"
G01_MIRROR = "1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF"


class Glider:
    name = "glider"
    title = "G01 glider collider"
    machines = {G01: False, G01_MIRROR: True}
    xnote = "cells, absolute (0 = start cell; the mirror machine is drawn mirrored, like its model)"
    tnote = "one row per return of the head to the left end (an odd return counts its three extra visits as one)"
    kinds = [("left end", "the glider gun at the left end, 0001100"),
             ("glider", "a lone glider in one of its seven shapes (written as runs ones.zeros): "
                        "4.2, 12.2, 4.4 4.2, 4.2 12.2, 4.2 4.2, 20.2, 16.2"),
             ("merged", "anything else within one background word: merged gliders, the variant shapes after an "
                        "odd return, a new glider being born"),
             ("right end", "the slowly growing structure at the right end")]

    SHAPES = {"4.2", "12.2", "4.4 4.2", "4.2 12.2", "4.2 4.2", "20.2", "16.2"}

    def __init__(self, machine):
        self.mirror = self.machines[machine]
        self.mod = _load("g01_particles", os.path.join(HOLD, G01, "py", "particles.py"))

    def segs(self, c):
        m = self.mod
        segs = [(c["lo"], 7, 0, "left end")]
        cls = m.clusters_of(c["body"])
        for i, cl in enumerate(cls):
            x0 = cl[0][0]
            x1 = cl[-1][0] + cl[-1][1] + max(cl[-1][2], 0)
            if i == len(cls) - 1:
                segs.append((x0, x1 - x0, 3, "right end " + " ".join(f"{o}.{max(z, 0)}" for _, o, z in cl)))
                continue
            try:
                lab = m.shape(m.render(cl))
            except m.Unknown:
                lab = " ".join(f"{o}.{z}" for _, o, z in cl)
            segs.append((x0, x1 - x0, 1 if lab in self.SHAPES else 2, lab))
        return segs

    def direct(self, frm, n, every=1):
        lines = self.mod.returns_lines(self.mirror, max(int(frm) * 4, 10 ** 6))
        while True:
            rs = [self.mod.parse_return(l) for l in lines]
            rs = [r for r in rs if r["k"] >= frm]
            if len(rs) >= n * every or len(lines) > 10 ** 7:
                break
            lines = self.mod.returns_lines(self.mirror, int(rs[-1]["k"] * 2 if rs else frm * 8) + 10 ** 6)
        return rs

    def machine_frames(self, frm, n, every):
        rs = self.direct(frm, n, every)
        out = []
        for i, r in enumerate(rs[::every][:n]):
            out.append(frame(r["k"], i * every, r["lo"], r["hi"], self.segs(r)))
        return out

    def model_frames(self, frm, n, every):
        rs = self.direct(frm, 1)
        lines = self.mod.returns_lines(self.mirror, 10 ** 6)
        first = [self.mod.parse_return(l) for l in lines][self.mod.FIRST]
        c = rs[0] if rs and rs[0]["ok"] and rs[0]["k"] > first["k"] else first
        out, i = [], 0
        while len(out) < n:
            if i % every == 0:
                out.append(frame(c.get("k"), i, c["lo"], c["hi"], self.segs(c),
                                 note=("odd return: " + c["src"]) if c.get("odd") else None))
            c = self.mod.step(c)
            i += 1
        return out

    def check(self, frm, n):
        """Free-running model against the direct returns (positions and items), from the same start."""
        rs = self.direct(frm, n + 4 * n // 10 + 8)
        c = rs[0]
        j, ok = 0, 0
        for _ in range(n):
            c2 = self.mod.step(c)
            j += 4 if c2["odd"] else 1
            if j >= len(rs):
                break
            r = rs[j]
            if (r["lo"], r["body"]) != (c2["lo"], c2["body"]):
                return dict(ok=False, compared=ok, at_step=r["k"])
            c = dict(c2, k=r["k"])
            ok += 1
        return dict(ok=True, compared=ok, first_step=rs[0]["k"], last_step=rs[j]["k"])


# ------------------------------------------------------------------ family: the (1110)^n particle system

PS = "1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE"


class PS1110:
    name = "ps1110"
    title = "(1110)^n particle system"
    # machine -> (pmc start state of the shared table, sample state, side, mirrored)
    machines = {PS: (0, "F", "L", False),
                "1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC": (5, "A", "L", False),
                "1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---": (3, "E", "R", True)}
    xnote = "cells from the left end of the tape (the third machine mirrored, as in its particle model)"
    tnote = "one row per sweep start (the rightward state on the second cell of the leftmost block)"
    kinds = [("gadget", "the left gadget (block 4 when idle; 6, 2, 3 while it absorbs a wall and emits a runner)"),
             ("wall 1", "a wall in its 1 form (block 1^1 0)"),
             ("wall 5", "a wall in its 5 form (block 1^5 0)"),
             ("runner", "a runner (block 2)"),
             ("fused", "a runner passing a wall: block 0 (runner + 1-wall) or 4 (runner + 5-wall)"),
             ("contact", "walls in contact (blocks 7, 9) and anything else")]

    def __init__(self, machine):
        self.m = machine
        self.s0, self.state, self.side, self.mirror = self.machines[machine]

    @staticmethod
    def kind(k, first):
        if first:
            return 0
        return {1: 1, 5: 2, 2: 3, 0: 4, 4: 4}.get(k, 5)

    def segs_blocks(self, bl):
        """bl: list of (x, k) blocks, the first one the gadget."""
        return [(x, k + 1, self.kind(k, i == 0), str(k)) for i, (x, k) in enumerate(bl) if i == 0 or k != 3]

    def tokens_cells(self, toks):
        s = []
        for v in toks:
            s.append("1110" * (-v) if v < 0 else "1" * v + "0")
        return "".join(s)

    def direct(self, frm, n, every=1):
        maxsteps = max(frm * 3, 10 ** 6)
        while True:
            fr = psnap(self.m, maxsteps, self.state, self.side, 1, "x", 1, frm, n * every * 2 + 10)
            good = []
            for f in fr:
                if len(f) == 2:
                    continue
                k, h, lo, cells = f
                if self.mirror:
                    hi = lo + len(cells) - 1
                    if hi != h + 1 or cells[-1] != "1":
                        continue
                    cells = cells[::-1]
                else:
                    if lo != h - 1 or cells[0] != "1":
                        continue
                good.append((k, cells.rstrip("0") + "0"))
            if len(good) >= n * every or maxsteps > 10 ** 11:
                return good[::every][:n]
            maxsteps *= 4

    def frame_cells(self, k, i, cells):
        bl = blocks_of(cells)
        return frame(k, i, 0, len(cells), self.segs_blocks(bl))

    def machine_frames(self, frm, n, every):
        return [self.frame_cells(k, i * every, c) for i, (k, c) in enumerate(self.direct(frm, n, every))]

    def pmc(self, frm, n, every):
        src = os.path.join(HOLD, PS, "particle-model", "pmc.cpp")
        exe = _build(src, "particles_pmc", cxx=True)
        d = tempfile.mkdtemp(prefix="pmc_frames_")
        env = dict(os.environ, LR_CKPT=os.path.join(d, "ck"), PMC_FRAMES=os.path.join(d, "f.txt"),
                   PMC_FRAME_FROM=str(frm), PMC_FRAME_EVERY=str(every), PMC_FRAME_MAX=str(n))
        subprocess.run([exe, str(self.s0), "1e18"], env=env, check=True, capture_output=True)
        out = []
        for line in open(os.path.join(d, "f.txt")):
            f = list(map(int, line.split()))
            out.append((f[0], f[1], f[3:3 + f[2]]))
        return out

    def model_frames(self, frm, n, every):
        out = []
        for k, cyc, toks in self.pmc(max(frm, 10 ** 5), n, every):
            out.append(self.frame_cells(k, cyc, self.tokens_cells(toks)))
        return out

    def check(self, frm, n):
        mod = self.pmc(max(frm, 10 ** 5), n, 1)
        first = mod[0][0]
        dr = {k: c for k, c in self.direct(first, n + 2)}
        bad = [k for k, _, toks in mod if dr.get(k) != self.tokens_cells(toks)]
        return dict(ok=not bad, compared=len(mod) - len(bad), first_step=first, last_step=mod[-1][0],
                    **({"at_step": bad[0]} if bad else {}))


# ------------------------------------------------------------------ family: base-4 wall counters (digits.py)

class WC4:
    name = "wc4"
    title = "base-4 wall counter"
    # machine -> (sample state, read, carry digit, background word)
    machines = {"1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA": ("A", 1, "W3", "110"),
                "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---": ("C", 0, "S3", "100")}
    xnote = "cells from the leftmost 1 (the counter's high end); the head is at the right end"
    tnote = "one row per sweep (one increment of the counter)"

    def __init__(self, machine):
        self.m = machine
        self.state, self.read, carry, self.bg = self.machines[machine]
        self.carry = (carry,)
        self.mod = _load("digits_" + machine[:12], os.path.join(HOLD, machine, "py", "digits.py"),
                         os.path.join(REPO, "tools", "py"))
        self.spec = self.mod.SPEC
        names = sorted(n for n in self.spec.shapes)
        digit = [n for n in names if re.fullmatch(r"[WS]\d", n)]
        rest = [n for n in names if n not in digit]
        self.kinds = [(n, "digit %s: %s" % (n[1], self.cells_of(n))) for n in digit] + \
                     [(n, "wall %s" % self.cells_of(n)) for n in rest] + [("end", "the end word next to the head")]
        self.kidx = {k: i for i, (k, _) in enumerate(self.kinds)}

    def cells_of(self, shape):
        return " ".join(self.mod.bw(b) for b in self.spec.shapes[shape])

    def segs(self, st):
        _, digits, last, end = st
        x, segs, rw = 0, [], len(self.spec.runw)
        for sh, k in digits:
            x += k * rw
            w = sum(a + b for a, b in self.spec.shapes[sh])
            segs.append((x, w, self.kidx[sh], sh))
            x += w
        x += last * rw
        ew = len(self.spec.ends[end])
        segs.append((x, ew, self.kidx["end"], end))
        return segs, x + ew + 1

    def direct(self, frm, n, every=1):
        maxsteps = max(frm * 3, 10 ** 6)
        while True:
            fr = psnap(self.m, maxsteps, self.state, "R", -1, self.read, 1, frm, n * every + 10)
            good = []
            for f in fr:
                if len(f) == 2:
                    continue
                k, h, lo, cells = f
                a = self.spec.parse_cells("B" + cells[:h - lo])
                if a is not None:
                    good.append((k, (a[0], list(a[1]), a[2], a[3])))
            if len(good) >= n * every or maxsteps > 10 ** 11:
                return good[::every][:n]
            maxsteps *= 4

    def frames_of(self, seq):
        out = []
        for i, (k, st) in seq:
            segs, hi = self.segs(st)
            out.append(frame(k, i, 0, hi, segs, head=hi - 1))
        return out

    def machine_frames(self, frm, n, every):
        return self.frames_of(enumerate_every(self.direct(frm, n, every), every))

    def run_model(self, frm, n, every):
        if isinstance(frm, str) and frm.startswith("state:"):
            # a saved digit-model state of the machine's folder (py/state_*.json), far beyond any direct run
            js = json.load(open(os.path.join(HOLD, self.m, "py", frm[6:])))
            st = (js["ctx"], [(w, int(r)) for w, r in js["digits"]], int(js["last"]), js["end"])
            k = int(js["steps"])
        else:
            k, st = self.direct(frm, 1)[0]
        seq, i = [], 0
        while len(seq) < n:
            if i % every == 0:
                seq.append((i, (k, st)))
            r = self.spec.sweep(st, carry=self.carry)
            if r[0] != "ok":
                break
            st, k = r[1], k + r[2]
            i += 1
        return seq

    def model_frames(self, frm, n, every):
        return self.frames_of(self.run_model(frm, n, every))

    def check(self, frm, n):
        mod = self.run_model(frm, n, 1)
        dr = dict(self.direct(mod[0][1][0], n + 5))
        bad = [k for _, (k, st) in mod if dr.get(k) != st]
        return dict(ok=not bad, compared=len(mod) - len(bad), first_step=mod[0][1][0], last_step=mod[-1][1][0],
                    **({"at_step": bad[0]} if bad else {}))


def enumerate_every(seq, every):
    return [(i * every, x) for i, x in enumerate(seq)]


# ------------------------------------------------------------------ family: base-5 wall counters (vsim.py)

V5 = "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---"


class WC5:
    name = "wc5"
    title = "base-5 wall counter on 0001"
    # machine -> sample state (head on the leftmost visited cell)
    machines = {"1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---": "D",
                "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---": "D",
                "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---": "D",
                "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---": "D",
                "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---": "D",
                V5: "A",
                "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---": "A",
                "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---": "A"}
    xnote = "cells from the head, which is on the leftmost visited cell (the counter's low end)"
    tnote = "one row per visit (one increment of the counter)"
    DIG = {"0011": "a", "0011001": "b", "001101": "c", "00111": "d", "00101": "e", "00001": "z", "0": "z"}
    kinds = [("a", "digit 1: 0011"), ("b", "digit 2: 0011001"), ("c", "digit 3: 001101"), ("d", "digit 4: 00111"),
             ("e", "digit 0: 00101"), ("other", "anything else: digits in contact, an empty digit z = 00001"),
             ("end", "the left end and the right wall 001")]

    def __init__(self, machine):
        self.m = machine
        self.Q = self.machines[machine]
        # the D machines also return to the left end in a 5-step visit that only moves the head one cell; their
        # README samples D reading a 1, and so do the rows here (the model still runs every visit)
        self.read = "1" if self.Q == "D" else "x"
        pydir = os.path.join(HOLD, V5, "py")
        self.mod = _load("vsim", os.path.join(pydir, "vsim.py"), pydir)

    def segs(self, items):
        x, segs = 0, []
        for i, it in enumerate(items):
            if isinstance(it, tuple):
                x += 4 * it[1]
                continue
            d = self.DIG.get(it)
            kind = 6 if (i == 0 or i == len(items) - 1) else ("abcde".index(d) if d and d != "z" else 5)
            segs.append((x, len(it), kind, d or it))
            x += len(it)
        return segs, x

    def direct(self, frm, n, every=1):
        maxsteps = max(frm * 3, 10 ** 6)
        while True:
            fr = psnap(self.m, maxsteps, self.Q, "L", -1, self.read, every, frm, n + 2)
            good = [(f[0], f[3]) for f in fr if len(f) == 4]
            if len(good) >= n or maxsteps > 10 ** 11:
                return good[:n]
            maxsteps *= 4

    def frames_of(self, seq):
        out = []
        for i, (k, items) in seq:
            segs, hi = self.segs(items)
            out.append(frame(k, i, 0, hi, segs, head=0))
        return out

    def machine_frames(self, frm, n, every):
        return self.frames_of([(i * every, (k, self.mod.tokenize(c.rstrip("0")))) for i, (k, c)
                               in enumerate(self.direct(frm, n, every))])

    def run_model(self, frm, n, every):
        k, cells = self.direct(max(frm, 2000), 1)[0]
        v = self.mod.VSim(self.m, self.Q, cells, k)
        v.wcost = self.wcost(v)
        seq, i = [], 0
        while len(seq) < n:
            row = self.read == "x" or (isinstance(v.items[0], str) and v.items[0][0] == self.read)
            if row and i % every == 0:
                seq.append((i, (v.steps, list(v.items))))
            if v.visit() != "ok":
                break
            i += row
        return seq

    def model_frames(self, frm, n, every):
        return self.frames_of(self.run_model(frm, n, every))

    def wcost(self, v):
        """Steps per background word removed from a long run that the head crosses (there and back).  vsim.py
        measures it on a tape of its own family's left end ('00'); here it is measured on the start tape itself:
        its left gap cut to 20 and to 21 words."""
        items = [(("W", min(it[1], 24)) if isinstance(it, tuple) else it) for it in v.items]
        for _ in range(4):        # a visit that does not cross the gap (e.g. the short left-end visit) says nothing
            j = next(i for i, it in enumerate(items) if isinstance(it, tuple))
            a, b = list(items), list(items)
            a[j], b[j] = ("W", 20), ("W", 21)
            ra, rb = v.small(tuple(a), True), v.small(tuple(b), True)
            if rb[2] != ra[2]:
                return rb[2] - ra[2]
            items = [(("W", min(it[1], 24)) if isinstance(it, tuple) else it) for it in ra[1]]
        return v.wcost

    def check(self, frm, n):
        mod = self.run_model(frm, n, 1)
        dr = {k: self.mod.tokenize(c.rstrip("0")) for k, c in self.direct(mod[0][1][0], n + 2)}
        bad = [k for _, (k, it) in mod if dr.get(k) != it]
        return dict(ok=not bad, compared=len(mod) - len(bad), first_step=mod[0][1][0], last_step=mod[-1][1][0],
                    **({"at_step": bad[0]} if bad else {}))


FAMILIES = [Glider, PS1110, WC4, WC5]


def family_of(machine):
    for F in FAMILIES:
        if machine in F.machines:
            return F(machine)
    raise SystemExit("no particle model for %s; known: %s" % (machine, ", ".join(m for F in FAMILIES for m in F.machines)))


# ------------------------------------------------------------------ output

PALETTE = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17", "#6a4ce2", "#ec4647"]
PALETTE_DARK = ["#338ced", "#e76624", "#00a888", "#d28e05", "#e24d8b", "#0aac23", "#9887ef", "#eb6263"]
NEUTRAL = ("#8a8a8a", "#9c9c9c")
NEUTRAL_KINDS = ("end", "left end", "right end", "gadget", "other", "contact")


def kind_colors(kinds):
    out, slot = [], 0
    for name, _ in kinds:
        if name in NEUTRAL_KINDS:
            out.append(NEUTRAL)
        else:
            out.append((PALETTE[slot], PALETTE_DARK[slot]))
            slot += 1
    return out


def start_tag(frm):
    if isinstance(frm, str):
        return re.sub(r"[^0-9a-z.e]", "", frm.split(":")[-1].replace(".json", ""))
    return "%.0e" % frm if frm >= 1000 else str(frm)


def diagram(fam, machine, source, frames, frm, every, check=None, clip=None):
    labels, lidx = [], {}
    rows = []
    for f in frames:
        segs = []
        if clip is not None:
            f = dict(f, hi=min(f["hi"], f["lo"] + clip), segs=[sg for sg in f["segs"] if sg[0] < f["lo"] + clip])
        for x, w, k, lab in f["segs"]:
            if lab not in lidx:
                lidx[lab] = len(labels)
                labels.append(lab)
            segs.append([x, w, k, lidx[lab]])
        row = dict(t=str(f["t"]) if f["t"] is not None else None, n=f["n"], lo=f["lo"], hi=f["hi"], s=segs)
        for key in ("h", "note"):
            if key in f:
                row[key] = f[key]
        rows.append(row)
    cols = kind_colors(fam.kinds)
    xnote = fam.xnote + (", cut to the first %d cells" % clip if clip is not None else "")
    return dict(id="%s-%s-%s-%s-%d" % (fam.name, machine, source, start_tag(frm), every), family=fam.name,
                family_title=fam.title, machine=machine, source=source, start=str(frm), every=every,
                xnote=xnote, tnote=fam.tnote, clip=clip,
                kinds=[dict(name=n, desc=d, color=c[0], dark=c[1]) for (n, d), c in zip(fam.kinds, cols)],
                labels=labels, frames=rows, check=check)


def svg(d, width=900, rowh=None):
    """A static picture: one row per frame, cells scaled to the widest frame."""
    fr = d["frames"]
    xmin = min(f["lo"] for f in fr)
    xmax = max(f["hi"] for f in fr)
    rowh = rowh or max(1, min(4, 900 // max(1, len(fr))))
    sx = (width - 20) / max(1, xmax - xmin)
    h = rowh * len(fr) + 40
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" '
           'font-family="system-ui,sans-serif" font-size="11">' % (width, h, width, h),
           '<rect width="100%%" height="100%%" fill="#ffffff"/>',
           '<text x="10" y="14" fill="#191919">%s, %s (%s), %d rows from step %s</text>'
           % (d["family_title"], d["machine"], d["source"], len(fr), fr[0]["t"])]
    for i, f in enumerate(fr):
        y = 24 + i * rowh
        out.append('<rect x="%.1f" y="%d" width="%.1f" height="%d" fill="#f1f1f1"/>'
                   % (10 + (f["lo"] - xmin) * sx, y, max(0.5, (f["hi"] - f["lo"]) * sx), rowh))
        for x, w, k, _ in f["s"]:
            out.append('<rect x="%.1f" y="%d" width="%.1f" height="%d" fill="%s"/>'
                       % (10 + (x - xmin) * sx, y, max(1.0, w * sx), rowh, d["kinds"][k]["color"]))
    lx = 10
    for k in d["kinds"]:
        out.append('<rect x="%d" y="%d" width="10" height="10" fill="%s"/><text x="%d" y="%d" fill="#191919">%s</text>'
                   % (lx, h - 13, k["color"], lx + 14, h - 4, k["name"]))
        lx += 24 + 7 * len(k["name"])
    out.append("</svg>")
    return "\n".join(out)


def build(machine, source="model", frm=0, n=300, every=1, out=None, want_svg=False, check_n=0, clip=None):
    fam = family_of(machine)
    frames = (fam.model_frames if source == "model" else fam.machine_frames)(frm, n, every)
    chk = fam.check(frm, check_n) if check_n else None
    d = diagram(fam, machine, source, frames, frm, every, chk, clip)
    nseg = sum(len(f["s"]) for f in d["frames"])
    if nseg > 200000:
        print("warning: %d bars in %s; use fewer --frames or --clip" % (nseg, d["id"]), file=sys.stderr)
    if out:
        os.makedirs(out, exist_ok=True)
        with open(os.path.join(out, d["id"] + ".json"), "w") as f:
            json.dump(d, f, separators=(",", ":"))
        size = os.path.getsize(os.path.join(out, d["id"] + ".json"))
        if size > 900000:
            print("warning: %s is %d bytes; the project keeps files under 1 MB" % (d["id"], size), file=sys.stderr)
        if want_svg:
            with open(os.path.join(out, d["id"] + ".svg"), "w") as f:
                f.write(svg(d))
    return d


# The diagrams of pages/holdouts/particles/: (machine, source, from, frames, every, check frames, clip cells)
GALLERY = [
    (G01, "model", 10 ** 6, 400, 1, 1000, None),
    (G01, "model", 10 ** 9, 400, 25, 0, None),
    (G01_MIRROR, "model", 10 ** 6, 400, 1, 1000, None),
    (PS, "model", 10 ** 6, 400, 1, 1000, None),
    (PS, "model", 10 ** 10, 400, 1, 0, 2500),
    ("1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC", "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---", "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA", "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA", "model", "state:state_3.55e38.json", 400, 1, 0, None),
    ("1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---", "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---", "model", "state:state_2.88e90.json", 250, 1, 0, None),
    ("1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---", "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---", "model", 10 ** 9, 400, 1, 0, None),
    ("1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---", "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---", "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---", "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---", "model", 10 ** 6, 400, 1, 1000, None),
    (V5, "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---", "model", 10 ** 6, 400, 1, 1000, None),
    ("1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---", "model", 10 ** 6, 400, 1, 1000, None),
]


def gallery(out, do_check):
    index = []
    for m, src, frm, n, every, chk, clip in GALLERY:
        d = build(m, src, frm, n, every, out, False, chk if do_check else 0, clip)
        index.append(dict(id=d["id"], family=d["family"], family_title=d["family_title"], machine=m, source=src,
                          start=str(frm), every=every, rows=len(d["frames"]), check=d["check"]))
        print(d["id"], len(d["frames"]), "rows", d["check"], flush=True)
    with open(os.path.join(out, "index.json"), "w") as f:
        json.dump(index, f, indent=1)


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["list", "build", "check", "gallery"])
    ap.add_argument("machine", nargs="?")
    ap.add_argument("--source", default="model", choices=["model", "machine"])
    ap.add_argument("--from", dest="frm", type=float, default=1e6)
    ap.add_argument("--frames", type=int, default=300)
    ap.add_argument("--every", type=int, default=1)
    ap.add_argument("--out", default=os.path.join(REPO, "pages", "holdouts", "particles"))
    ap.add_argument("--svg", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--clip", type=int, default=None, help="draw only the first CELLS cells of each row")
    ap.add_argument("--state", default=None, help="wc4 only: start from the saved state py/STATE (a .json)")
    a = ap.parse_args(argv)
    if a.cmd == "list":
        for F in FAMILIES:
            for m in F.machines:
                print(F.name, m)
    elif a.cmd == "build":
        frm = "state:" + a.state if a.state else int(a.frm)
        d = build(a.machine, a.source, frm, a.frames, a.every, a.out, a.svg, 0, a.clip)
        print("wrote", os.path.join(a.out, d["id"] + ".json"), len(d["frames"]), "rows")
    elif a.cmd == "check":
        print(json.dumps(family_of(a.machine).check(int(a.frm), a.frames)))
    else:
        gallery(a.out, a.check)


if __name__ == "__main__":
    main(sys.argv[1:])
