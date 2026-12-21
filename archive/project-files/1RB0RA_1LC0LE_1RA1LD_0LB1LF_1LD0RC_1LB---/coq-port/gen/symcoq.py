"""Coq (busycoq) proofs of the symbolic runs of bbtools.symtm.

`prove_coq(machine, name, start, end, ...)` runs bbtools.symtm exactly as `prove` does (same trace, same final
configuration) and writes the theorem as a busycoq lemma `start -->+ fin` over the vocabulary of H112769_Base.v:
`a >> s` for a cell, `rep n w s` for a repeat, `blank`, and contexts.  Single steps between crossings are checked by
computation (`run`/`run1`: busycoq's multistep_c under vm_compute), crossings by `cross_r`/`cross_l`, re-bracketings
by `rep_rotate`.
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
BBX = os.environ.get("BBX", "/home/user/busy-beaver-explorer")
sys.path.insert(0, os.path.join(BBX, "tools/py"))
from bbtools import symtm
from bbtools.symtm import Config, Ctx, Blank, Rep, Lin, run, _segments, ProofError, TouchContext, NeedSplit, Halted
from bbtools.machine import Machine, STATES

SYM = {0: "S0", 1: "S1"}
# context names that would clash with state names or Coq keywords
CTXMAP = {"A": "Ta", "B": "Tb", "C": "Tc", "D": "Td", "E": "Te", "F": "Tf"}


def cname(n):
    return CTXMAP.get(n, n)


def nat(e):
    """A count, constant first, so that `rep (3 + y) w s` unfolds by computation."""
    parts = [(v if a == 1 else f"{a} * {v}") for v, a in sorted(e.c.items())]
    if not parts:
        return str(e.k)
    s = " + ".join(parts)
    if e.k:
        return f"{e.k} + {s}" if len(parts) == 1 else f"{e.k} + ({s})"
    return s


def word(w):
    return "[" + "; ".join(SYM[x] for x in w) + "]"


def right_term(tks):
    acc = None
    for t in reversed(tks):
        if isinstance(t, Ctx):
            assert acc is None
            acc = cname(t.name)
        elif isinstance(t, Blank):
            assert acc is None
            acc = "blank"
        elif isinstance(t, int):
            acc = f"{SYM[t]} >> {acc}"
        elif isinstance(t, Rep):
            if t.n.is_zero():
                continue
            acc = f"rep ({nat(t.n)}) {word(t.word)} ({acc})"
    if acc is None:
        raise ValueError("right tokens must end with a context or blank tape")
    return acc


def left_term(tks):
    acc = None
    for t in tks:
        if isinstance(t, Ctx):
            assert acc is None
            acc = cname(t.name)
        elif isinstance(t, Blank):
            assert acc is None
            acc = "blank"
        elif isinstance(t, int):
            acc = f"{SYM[t]} >> {acc}"
        elif isinstance(t, Rep):
            if t.n.is_zero():
                continue
            acc = f"rep ({nat(t.n)}) {word(tuple(reversed(t.word)))} ({acc})"
    if acc is None:
        raise ValueError("left tokens must start with a context or blank tape")
    return acc


def cfg_term(c):
    return f"({left_term(c.left)}) {{{{{STATES[c.state]}}}}}> ({right_term(c.right)})"


def prove_coq(m, name, start, end, doc=None, max_moves=100000, cross=True, rotate=False, explicit=False, **_):
    """Returns (coq_text, final_config)."""
    m = Machine.parse(m) if isinstance(m, str) else m
    start = Config.parse(start) if isinstance(start, str) else start
    end = Config.parse(end) if isinstance(end, str) else end
    trace = []
    try:
        fin = run(m, start.copy(), lambda c: c.state == end.state and not c.steps.is_zero() and symtm.same_config(c, end),
                  max_moves=max_moves, cross=cross, trace=trace, rotate=rotate)
    except (TouchContext, NeedSplit, Halted, RuntimeError) as e:
        raise ProofError(f"{name}: {type(e).__name__}: {e}")
    vs = sorted(start.vars() | end.vars())
    ctxs = []
    for x in start.contexts() + end.contexts():
        if x not in ctxs:
            ctxs.append(x)
    binders = (f" ({' '.join(vs)} : nat)" if vs else "") + (f" ({' '.join(cname(x) for x in ctxs)} : Tape)" if ctxs else "")
    segs = _segments(trace, None)
    first = next((i for i, s in enumerate(segs) if s[0] == "steps"), None)
    if first is None:
        raise ProofError(f"{name}: no single step in the run")
    lines = []
    if doc:
        lines.append(f"(** {doc} *)")
    lines.append(f"Lemma {name}{binders} :")
    lines.append(f"  {cfg_term(start)} -->+")
    lines.append(f"  {cfg_term(fin)}.")
    lines.append("Proof.")
    for i, seg in enumerate(segs):
        kind, a, b = seg[0], seg[1], seg[2]
        prog = (i == first)
        if kind == "steps":
            n = seg[3]
            pf = f"run1 {n - 1}" if prog else f"run {n}"
        elif kind == "rot":
            x = seg[3]
            j = len(x.x)
            if x.side == "l":
                if x.rev:
                    xs, ys, y2s = tuple(reversed(x.x)), tuple(reversed(x.w2)), tuple(reversed(x.w))
                else:
                    xs, ys, y2s = tuple(reversed(x.x)), tuple(reversed(x.w)), tuple(reversed(x.w2))
                rest = left_term(a.left[:len(a.left) - 1 - j])
                lem = "eq_l"
            else:
                if x.rev:
                    xs, ys, y2s = x.x, x.w2, x.w
                else:
                    xs, ys, y2s = x.x, x.w, x.w2
                rest = right_term(a.right[j + 1:])
                lem = "eq_r"
            eq = f"rep_rotate ({nat(x.n)}) {word(xs)} {word(ys)} {word(y2s)} eq_refl ({rest})"
            if x.rev:
                eq = f"eq_sym ({eq})"
            pf = f"apply {lem}; exact ({eq})"
        else:
            x = seg[3]
            q = STATES[a.state]
            if x.d == "r":
                u_, w_, v_ = tuple(reversed(x.u)), x.w, tuple(reversed(x.v))
                lt = left_term(a.left[:len(a.left) - len(x.u)])
                rt = right_term(a.right[1:])
                lem = "cross_r"
            else:
                u_, w_, v_ = x.u, tuple(reversed(x.w)), x.v
                lt = left_term(a.left[:-1])
                rt = right_term(a.right[len(x.u):])
                lem = "cross_l"
            core = f"{lem} {q} {word(u_)} {word(w_)} {word(v_)} (fun L R => ltac:(run {x.s})) ({nat(x.k)})"
            pf = f"exact ({core} ({lt}) ({rt}))" if explicit else f"apply ({core})"
        if i == len(segs) - 1:
            lines.append(f"  {pf}.")
        else:
            if i < first:
                ch = "ep"
            elif i == first:
                ch = "pe"
            else:
                ch = "ee"
            lines.append(f"  apply ({ch} ({cfg_term(b)})); [{pf} |].")
    lines.append("Qed.")
    return "\n".join(lines) + "\n", fin


def rules_file(imports, theorems, doc):
    head = (f"(** {doc} *)\n\nFrom Coq Require Import Lists.List. Import ListNotations.\n"
            + "".join(f"From BusyCoq Require Import {i}.\n" for i in imports)
            + "Set Default Goal Selector \"!\".\nOpen Scope nat_scope.\n\n")
    return head + "\n".join(theorems)
