"""Macro simulation between stop points by cached symbolic templates, each one a Lean theorem.

Written for the hole-wandering solid block machines (group G13), usable for any machine whose tape at its stop points
is "a left part L, the head on a 0, then blocks of 1s separated by single 0s":

    L  S> 0 1^b1 0 1^b2 0 ... 0 1^bn 0^inf

A *stop point* is a configuration where the head is in state S (here E) on a 0 with a 1 to its right, optionally
excluding some left contexts (`exclude00`: not when the two cells left of the head are 0 0, unless only blank tape
is there).  From a stop point the macro step runs to the next one.  It does that on a *template*: the concrete
configuration with everything but the last K cells of L replaced by a context `L`, the first J blocks written as
`1 1 (11)^x r` (x a variable, r a literal remainder of T or T + 1 ones with the block's parity; short blocks literal)
and the rest replaced by a context `R`.  K, J and T grow until the symbolic run (bbtools.symtm, shift rules found as
needed) reaches the next stop point without looking into a context or needing a case split.  The result is the
template's end configuration, valid for every value of the variables and every tape in the contexts; the concrete
next stop point is that end with the concrete values put back.  Templates are cached, so a long run uses few of them,
and `lean_file` writes each used template as a theorem proved by `symtm.prove` (single steps by `rfl`, shift rules
by `TM.cross_r` / `TM.cross_l`).

What this gives, and what it does not: every macro step of a run is an instance of a template, and Lean checks every
template.  The chaining of the instances (that the concrete values fit the template) is done here in Python, so a run
of the macro simulator is trusted computation resting on Lean-checked steps, not a Lean proof of the run.
`check_direct` compares the stop points with a plain simulation.
"""
import sys

from .machine import Machine
from .symtm import (Config, run, NeedSplit, TouchContext, Halted, Rep, Ctx, Blank, Lin, _unroll_front, prove,
                    rules_file)


class Unknown(Exception):
    """The macro step could not be done (a tape outside the stop-point shape, or no template found)."""


def _cells_back(toks, k):
    """The possible last k cells of a left token list, as a set of tuples (None: blank tape reached first)."""
    if k == 0:
        return {()}
    if not toks:
        return {None}
    t = toks[-1]
    if isinstance(t, Blank):
        return {None}
    if isinstance(t, Ctx):
        raise TouchContext(t)
    if isinstance(t, int):
        return {(None if r is None else r + (t,)) for r in _cells_back(toks[:-1], k - 1)}
    out = set()
    if not t.n.surely_ge(1):
        out |= _cells_back(toks[:-1], k)
    rest = toks[:-1] + ([Rep(t.word, t.n - 1)] if not (t.n - 1).is_zero() else [])
    out |= _cells_back(rest + list(t.word), k)
    return out


def make_stop(state=4, exclude00=False):
    """The stop predicate: `state` on a 0 with a 1 to its right, after at least one step.  With `exclude00`, not when
    the two cells left of the head are 0 0 (unless only blank tape is to the left).  Raises NeedSplit or
    TouchContext when the template does not determine the answer."""
    def stop(c):
        if c.steps.is_zero() or c.state != state:
            return False
        try:
            cc = c.copy()
            if _unroll_front(cc.right) != 0:
                return False
            cc.right.pop(0)
            if _unroll_front(cc.right) != 1:
                return False
        except (NeedSplit, TouchContext):
            return False
        if exclude00:
            res = set()
            for o in _cells_back(list(c.left), 2):
                res.add(True if o is None else (o[-1] != 0 or o[-2] != 0))
            if len(res) > 1:
                raise NeedSplit("ambiguous stop")
            return res == {True}
        return True
    return stop


class StopMacro:
    def __init__(self, machine, state=4, exclude00=False, prefix=2):
        self.m = Machine.parse(machine) if isinstance(machine, str) else machine
        self.text = machine if isinstance(machine, str) else str(machine)
        self.state = state
        self.exclude00 = exclude00
        self.stop = make_stop(state, exclude00)
        self.prefix = prefix
        self.cache = {}       # template string -> ('ok', end Config) or failure
        self.used = {}        # template string -> number of uses

    # -- templates
    def _block(self, b, i, T):
        P = self.prefix
        if b < P + T + 2:
            return [1] * b, None, None
        r = T + ((b - P - T) % 2)
        return [1] * P + [Rep((1, 1), Lin(f"x{i}"))] + [1] * r, f"x{i}", (b - P - r) // 2

    def template(self, L, R, K, J, T):
        left = [Blank()] + list(L) if len(L) <= K else [Ctx("L")] + list(L[-K:])
        right, env = [0], {}
        for i, b in enumerate(R[:J]):
            tk, v, x = self._block(b, i, T)
            right += tk
            if v:
                env[v] = x
            if i < len(R) - 1:
                right.append(0)
        right.append(Blank() if J >= len(R) else Ctx("R"))
        return Config(left, self.state, right), env

    def step(self, L, R):
        """One macro step from the stop point (L, R): L the cells left of the head (first one a 1, or empty), R the
        block lengths.  Returns (L', R', steps, template) or (None, None, None, template) if the machine halts."""
        K, J, T = 2, 1, 3
        for _ in range(300):
            cfg, env = self.template(L, R, K, J, T)
            key = repr(cfg)
            res = self.cache.get(key)
            if res is None:
                try:
                    res = ("ok", run(self.m, cfg.copy(), self.stop, max_moves=20000, rotate=True))
                except TouchContext as e:
                    res = ("touch", str(e))
                except NeedSplit as e:
                    res = ("split", str(e))
                except Halted as e:
                    res = ("halt", str(e))
                except RuntimeError as e:
                    res = ("long", str(e))
                self.cache[key] = res
            if res[0] == "ok":
                break
            if res[0] == "touch" and res[1] == "L":
                K += 2
            elif res[0] == "touch" and res[1] == "R":
                J += 1
            elif res[0] == "split":
                T += 2
            elif res[0] == "halt":
                return None, None, None, key
            else:
                raise Unknown((res, key))
        else:
            raise Unknown(("no template", L[-20:], R[:5]))
        self.used[key] = self.used.get(key, 0) + 1
        f = res[1]

        def cells(toks):
            out = []
            for t in toks:
                if isinstance(t, int):
                    out.append(t)
                elif isinstance(t, Rep):
                    out.extend(list(t.word) * t.n.subs(env))
                else:
                    out.append(t)
            return out
        base = L[:len(L) - K] if isinstance(f.left[0], Ctx) else []
        newL = base + cells(f.left[1:])
        i = 0
        while i < len(newL) and newL[i] == 0:
            i += 1
        newL = newL[i:]
        rt = cells(f.right)
        if rt[0] != 0:
            raise Unknown(("end not on a 0", key))
        tail, s = rt[-1], "".join(map(str, rt[1:-1]))
        if isinstance(tail, Ctx):
            parts = s.split("0")
            if any(p == "" for p in parts[:-1]):
                raise Unknown(("two 0s in a row on the right", s[:60]))
            newR = [len(p) for p in parts[:-1]] + [len(parts[-1]) + R[J]] + list(R[J + 1:])
        else:
            parts = s.rstrip("0").split("0")
            if any(p == "" for p in parts):
                raise Unknown(("two 0s in a row on the right", s[:60]))
            newR = [len(p) for p in parts]
        return newL, newR, f.steps.subs(env), key

    # -- direct simulation, for checking
    def is_stop_direct(self, tape, pos, s, lo):
        if s != self.state or tape.get(pos, 0) != 0 or tape.get(pos + 1, 0) != 1:
            return False
        if self.exclude00 and any(tape.get(j, 0) for j in range(lo, pos)) and \
                tape.get(pos - 1, 0) == 0 and tape.get(pos - 2, 0) == 0:
            return False
        return True

    def direct_stops(self, nsteps, start_after=0):
        """Stop points of the plain run from blank tape: list of (step, L cells, R string)."""
        t = self.m.table
        tape, pos, s, lo, hi, out = {}, 0, 0, 0, 0, []
        for n in range(nsteps):
            r = tape.get(pos, 0)
            if n >= start_after and self.is_stop_direct(tape, pos, s, lo):
                cl = [tape.get(j, 0) for j in range(lo, pos)]
                while cl and cl[0] == 0:
                    cl.pop(0)
                rs = "".join(str(tape.get(j, 0)) for j in range(pos + 1, hi + 2)).rstrip("0")
                out.append((n, cl, rs))
            tr = t[s][r]
            if tr is None:
                out.append((n, "HALT", None))
                break
            w, d, s2 = tr
            tape[pos] = w
            pos += d
            s = s2
            lo, hi = min(lo, pos), max(hi, pos)
        return out

    def check_direct(self, nsteps, start_after=1000):
        """Run the macro simulator along the plain run's stop points and compare every one. Returns the number of stop
        points compared; raises AssertionError at the first difference."""
        ds = self.direct_stops(nsteps, start_after)
        k = 0
        while "00" in ds[k][2]:
            k += 1
        n, L, rs = ds[k]
        R = [len(x) for x in rs.split("0")]
        for j in range(k + 1, len(ds)):
            L, R, st, key = self.step(L, R)
            assert L is not None, ("macro halts", ds[j][0])
            n += st
            dn, dL, dR = ds[j]
            assert (dn, dL, dR) == (n, L, "0".join("1" * b for b in R)), (j, dn, n, key)
        return len(ds) - k - 1, ds[k]

    def first_stop(self, after=1000):
        for n, L, rs in self.direct_stops(10 ** 6, after):
            if "00" not in rs:
                return n, L, [len(x) for x in rs.split("0")]
        raise Unknown("no stop point")

    # -- Lean
    def lean_file(self, module, namespace, doc, prefix="t"):
        """A Lean file with one theorem per used template (most used first)."""
        ths = []
        for i, key in enumerate(sorted(self.used, key=lambda k: (-self.used[k], k))):
            f = self.cache[key][1]
            th, _ = prove(self.m, f"{prefix}{i}", Config.parse(key), f, rotate=True, count_first=True, max_seg=200,
                          doc=f"Template {i}: used {self.used[key]} times.")
            ths.append(th)
        return rules_file(module, namespace, ths, doc)
