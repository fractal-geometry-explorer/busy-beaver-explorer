#!/usr/bin/env python3
"""Branches of the first-return map of 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---, found and proved symbolically.

A round start is RS(n, T): A> (10)^4 110 (10)^n 10010 T.  With the short tail Ts = (10)^11 1 the tape is the
integer n (README: N = n + 1).  From RS(n, T) with n = a*i + b the counting phase is known in closed form
(`sweep0'`, `sweeps` of lean/Round.lean), and the conversion to the next round start is one symbolic run
(`bbtools.symtm`).  The script follows the rounds from RS(4i + r, Ts), splitting i into 2i and 2i + 1 whenever the
next n is not fixed mod 4, until the tail is Ts again (a branch of the first-return map), a round start that is
not of the form RS (the cells after the run of 10 are not 10010), or the depth limit.

usage: branches.py [DEPTH=6]          the tree of branches
       branches.py lean [DEPTH]       write ../lean/Branches.lean with one theorem per closed branch
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools import symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import Blank, Config, Lin, Rep, tokens  # noqa: E402

M = "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---"
MM = Machine.parse(M)
PAT = [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0]
TS = tokens("(10)^11 1 0^inf")
I = Lin("i")


def sub(x, env):
    if isinstance(x, Lin):
        return symtm.lin(x.subs(env))
    return [Rep(t.word, symtm.lin(t.n.subs(env))) if isinstance(t, Rep) else t for t in x]


def flat(tks):
    out = []
    for t in tks:
        if isinstance(t, Rep):
            if not t.n.is_const():
                return None
            out += list(t.word) * t.n.k
        elif isinstance(t, int):
            out.append(t)
    return out


def coef(n):
    """n = a*i + b"""
    return n.subs({"i": Lin(1)}).k - n.subs({"i": Lin(0)}).k, n.subs({"i": Lin(0)}).k


def parse_rs(right):
    """(n, T) if the tokens are (10)^4 110 (10)^n 10010 T, else None."""
    tk = list(right)
    lit = []
    while tk and isinstance(tk[0], int) and len(lit) < 11:
        lit.append(tk.pop(0))
    if lit != PAT:
        return None
    m = Lin(0)
    while tk:
        if len(tk) >= 2 and tk[0] == 1 and tk[1] == 0:
            m = m + Lin(1); tk = tk[2:]
        elif isinstance(tk[0], Rep) and set(tk[0].word[0::2]) == {1} and set(tk[0].word[1::2]) == {0} and len(tk[0].word) % 2 == 0:
            m = m + (len(tk[0].word) // 2) * tk[0].n; tk = tk[1:]
        else:
            break
    if tk[:3] != [0, 1, 0]:
        return None
    return m - Lin(1), tk[3:]


def conv_start(n, T):
    a, b = coef(n)
    assert a % 4 == 0 and a > 0
    r = b % 4
    q = Lin(b // 4) + (a // 4) * I            # n = 4q + r
    if r in (2, 3):
        j, x, extra, a1 = q, ("1 0" if r == 3 else ""), "1 1 0", 6 * q + Lin(7)
    else:
        j = q - Lin(1)
        x, extra, a1 = ("1 0" if r == 1 else ""), "1 1 0 1 1 0", 6 * j + Lin(10)
    if coef(j)[1] < 0:
        return None
    c = Config.parse(f"0^inf A> (10)^{a1} 1 1 0 {x} 1 0 0 1 0 (110110)^{j} {extra} 0^inf")
    c.right = c.right[:-1] + list(T)
    return c, j, r


def round_start(c):
    f = []
    for t in c.right:
        if isinstance(t, int):
            f.append(t)
        else:
            break
    return (not c.steps.is_zero() and c.state == 0 and len(c.left) == 1 and isinstance(c.left[0], Blank)
            and f[:11] == PAT)


def explore(n0, n, T, rounds, depth, out, path):
    """n0: the first n (in i); (n, T): the current round start."""
    a, b = coef(n)
    if a % 4:
        if depth == 0:
            out.append(("depth", n0, n, rounds, path)); return
        for e in (2 * I, 2 * I + Lin(1)):
            env = {"i": e}
            explore(sub(n0, env), sub(n, env), sub(T, env), [(k, sub(s, env), sub(t, env), env_chain + [e]) for k, s, t, env_chain in rounds],
                    depth - 1, out, path)
        return
    cs = conv_start(n, T)
    if cs is None:
        # small case: shift i by one
        env = {"i": I + Lin(1)}
        out.append(("small", n0, n, rounds, path))
        return explore(sub(n0, env), sub(n, env), sub(T, env), [(k, sub(s, env), sub(t, env), ch + [I + Lin(1)]) for k, s, t, ch in rounds], depth, out, path)
    c, j, r = cs
    start = c.copy()
    try:
        symtm.run(MM, c, round_start, max_moves=40000, rotate=True)
    except symtm.Halted:
        out.append(("HALT", n0, n, rounds, path)); return
    except (symtm.NeedSplit, RuntimeError) as e:
        out.append((f"stuck:{type(e).__name__}", n0, n, rounds, path)); return
    p = parse_rs(c.right)
    rounds = rounds + [(len(rounds), n, T, [])]
    if p is None:
        out.append(("other form", n0, n, rounds, path + [repr(c)[:160]])); return
    n2, T2 = p
    if flat(T2) == flat(TS):
        out.append(("return", n0, n2, rounds, path)); return
    if len(rounds) >= 12:
        out.append(("long", n0, n2, rounds, path)); return
    explore(n0, n2, T2, rounds, depth, out, path)


def lean_round(name, n, T, thms):
    """Conversion and round theorems for RS(n, T); returns (steps term, B term, n2, T2)."""
    c, j, r = conv_start(n, T)
    start = c.copy()
    symtm.run(MM, c, round_start, max_moves=40000, rotate=True)
    n2, T2 = parse_rs(c.right)
    conv, _ = symtm.prove(M, name + "_conv", start, c, rotate=True, count_first=True, max_seg=300,
                          doc="A conversion of this branch: from the end of the counting phase to the next round start.")
    thms.append(conv)
    x = 1 if r in (1, 3) else 0
    K = (2 * j).lean() if r in (2, 3) else (2 * j + Lin(1)).lean()
    Bt = (n - Lin(2)).lean()
    Tt, T2t = symtm.right_term(T), symtm.right_term(T2)
    st = f"(8 * ({Bt}) + 125) + ((({K}) * (14 * 6 + 8 * {x} + 83) + 58 * tri ({K})) + ({c.steps.lean()}))"
    Kl = 2 * j if r in (2, 3) else 2 * j + Lin(1)
    At = (Lin(6) + 3 * Kl).lean()
    thms.append(f"""theorem {name} (i : Nat) :
    steps ({st})
      (RS (({Bt}) + 2) ({Tt})) = some (RS ({n2.lean()}) ({T2t})) := by
  have h1 := sweep0' ({Bt}) ({Tt})
  have h2 := sweeps {x} ({Tt}) ({K}) 6 0
  rw [show {x} + 2 * ({K}) = {Bt} by omega, show 6 + 3 * ({K}) = {At} by omega, show 0 + ({K}) = {K} by omega] at h2
  have h3 := steps_conv ({name}_conv i) (a' := CF ({At}) {x} ({K}) ({Tt})) (b' := RS ({n2.lean()}) ({T2t}))
    (by simp only [CF]; tf_eq) (by simp only [RS]; tf_eq)
  exact steps_seq trans h1 (steps_seq trans h2 h3)
""")
    return st, Bt, n2, T2


def gen_lean(depth):
    out = []
    for r in range(4):
        explore(4 * I + Lin(r + 8), 4 * I + Lin(r + 8), TS, [], depth, out, [])
    thms, docs = [], []
    for kind, n0, nR, rounds, path in out:
        if kind != "return":
            continue
        a, b = coef(n0)
        name = f"ret_{b}_mod_{a}"
        sts, hs = [], []
        for k, n, T, _ in rounds:
            st, Bt, n2, T2 = lean_round(f"{name}_r{k}", n, T, thms)
            sts.append(st)
            Tt = symtm.right_term(T)
            hs.append((f"{name}_r{k} i", Bt, n, Tt, n2))
        total = " + ".join(f"({x})" for x in sts)
        chain = None
        for call, Bt, n, Tt, n2 in reversed(hs):
            chain = f"({call})" if chain is None else f"(steps_seq trans ({call}) (steps_conv {chain} (congrArg (fun n => RS n _) (by omega)) rfl))"
        nest = sts[-1]
        for x in reversed(sts[:-1]):
            nest = f"({x}) + ({nest})"
        thms.append(f"""/-- A branch of the first-return map: n = {a} i + {b} (N = n + 1) returns to the short tail after
{len(rounds)} round{'s' if len(rounds) > 1 else ''} with n = {nR}. -/
theorem {name} (i : Nat) :
    steps ({nest})
      (RS ({a} * i + {b}) Ts) = some (RS ({nR.lean()}) Ts) :=
  steps_conv {chain} (by simp only [RS, Ts]; first | done | tf_eq) (by simp only [RS, Ts]; first | done | tf_eq)
""")
        docs.append(f"* `{name}`: `RS ({a} i + {b}) Ts → RS ({nR}) Ts`, {len(rounds)} round{'s' if len(rounds) > 1 else ''}")
    head = f"""import Round

/-!
# {M}: branches of the first-return map, proved

Generated by `py/branches.py` (`bbtools.symtm` for the conversions; the counting phase is `sweep0'` and `sweeps`
of `Round.lean`).  `RS n Ts` is a round start with the short tail; the tape is then the integer `n`.  Each theorem
below says: for every `i`, from `RS (a i + b) Ts` the machine reaches `RS (c i + d) Ts` in the stated number of
steps, with no halt in between.

{chr(10).join(docs)}
-/

namespace H9146

open TM

set_option maxRecDepth 20000

"""
    return head + "\n".join(thms) + "\nend H9146\n"


if __name__ == "__main__":
    args = [x for x in sys.argv[1:] if x != "lean"]
    depth = int(args[0]) if args else 6
    if "lean" in sys.argv:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Branches.lean")
        open(path, "w").write(gen_lean(depth))
        print("wrote", os.path.normpath(path))
        sys.exit()
    out = []
    for r in range(4):
        explore(4 * I + Lin(r + 8), 4 * I + Lin(r + 8), TS, [], depth, out, [])
    for kind, n0, n, rounds, path in out:
        a, b = coef(n0)
        print(f"n = {b} mod {a}: {kind}", f"after {len(rounds)} rounds, n -> {n}" if kind == "return" else f"at round {len(rounds)} n = {n}", *path)
