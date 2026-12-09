"""Generate lean/Reach.lean: from blank tape to a record of the wall model (kernel list simulation), then many
passes of the model (Pass.lean, `passN_spec`), all evaluated by the kernel.  usage: python3 py/reach.py REC PASSES"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from model import from_string, WIDX, TAIL
from sim import T as _T

LAM = {"1101": 0, "111111": 1, "111101111": 2}
ISt = lambda s: s in (0, 3, 5)
NEED = [0, 1, 0, 1, 0, 1, 0, 0, 1, 1]; DOUT = [0, 1, 0, 1, 0, 1, 0, 1, 1, 1]; LUP = [0, 0, 1] + [0] * 7
STR = {1: 32, 2: 18, 4: 18, 6: 18, 7: 30, 8: 30, 9: 26}; STT = {0: 5, 3: 9, 5: 11}; STX = {0: 22, 3: 30, 5: 34}


def mpass(lam, ws):      # mirror of Pass.lean
    if not ws:
        return {0: (1, 0, [], 18), 2: (0, 1, [], 32)}.get(lam)
    (s, n), rest = ws[0], ws[1:]
    if ISt(s):
        if NEED[s] + 1 > n:
            return None
        r = mpass(lam, rest)
        if r is None:
            return None
        l2, o, ws2, S = r
        a = n - NEED[s] - 1
        return l2, DOUT[s], [((s + 1) % 10, a + o + 1)] + ws2, 7 * (n - NEED[s]) + STT[s] + S + 13 * a + STX[s]
    if NEED[s] > n:
        return None
    return lam, DOUT[s], [((s + 1) % 10, n - NEED[s] + LUP[s])] + rest, STR[s]


def pass_(lam, n0, ws):
    r = mpass(lam, ws)
    if r is None:
        return None
    l2, o, ws2, S = r
    return l2, n0 + o, ws2, 10 + 7 * n0 + S + 13 * n0


def records(nrec):
    tape = {}; p = 0; s = 'A'; t = 0; hi = 0; lo = 0; k = 0
    while True:
        b = tape.get(p, 0); w, d, ns = _T[(s, b)]; tape[p] = w; p += d; s = ns; t += 1
        lo = min(lo, p)
        if p > hi:
            hi = p
            if s == 'B':
                if k == nrec:
                    return t, "".join(str(tape.get(i, 0)) for i in range(lo, hi))
                k += 1


def lean_ws(ws):
    return "[" + ", ".join(f"({s}, {n})" for s, n in ws) + "]"


def main(rec, npass):
    t, tape = records(rec)
    st = from_string(tape)
    lam = LAM[st.lam]; assert st.tail == TAIL
    ws = [(WIDX[st.lit[k]], st.n[k]) for k in range(1, len(st.lit))]
    n0 = st.n[0]
    cur = (lam, n0, ws); S = 0
    for i in range(npass):
        r = pass_(*cur)
        assert r is not None, f"pass {i} leaves the model"
        cur = r[:3]; S += r[3]
    l1, m1, ws1 = cur
    print(f"""import Pass

/-! # From blank tape into the wall model, and {npass} passes of it

Written by `py/reach.py {rec} {npass}`.  The first {t} steps are run by the list simulator of `tools/lean/TM/Fin.lean`
(evaluated by the kernel); they end at a record configuration of the wall model.  Then `passN_spec` gives {npass}
passes of the model (`mpass`, evaluated by the kernel), {S} more steps: in all {t + S} steps from blank tape, with
no halt, to a record configuration with {len(ws1)} walls.
-/

namespace H66058

open TM

/-- Blank tape reaches the record `Λ = 111101111`-type configuration of the model after {t} steps. -/
theorem reach_start : steps {t} init = some (record {lam} {n0} {lean_ws(ws)}) := by
  rw [record_eq]
  exact blank_reaches trans (by decide +kernel)

set_option maxRecDepth 200000 in
/-- {npass} passes of the wall model. -/
theorem reach_passes : steps {S} (record {lam} {n0} {lean_ws(ws)}) = some (record {l1} {m1} {lean_ws(ws1)}) :=
  passN_spec {npass} {lam} {n0} {lean_ws(ws)} {l1} {m1} {lean_ws(ws1)} {S} (by decide +kernel)

/-- From blank tape: {t + S} steps without a halt, ending at a record of the model. -/
theorem reach_total : steps {t + S} init = some (record {l1} {m1} {lean_ws(ws1)}) :=
  steps_congr trans (a := {t} + {S}) (by decide) (steps_seq trans reach_start reach_passes)

end H66058""")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
