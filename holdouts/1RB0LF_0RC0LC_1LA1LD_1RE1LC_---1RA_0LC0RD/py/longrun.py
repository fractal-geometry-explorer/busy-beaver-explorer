"""Run the wall model far beyond direct simulation: python3 py/longrun.py PASSES [LOGEVERY].
Starts from blank tape (the first records are simulated directly), prints a log line every LOGEVERY passes and
the list of generic (irregular) passes by kind."""
import sys, os, time, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *
from sim import T as _T


def first_record(nrec=400):
    tape = {}; p = 0; s = 'A'; t = 0; hi = 0; lo = 0; seen = 0
    while True:
        b = tape.get(p, 0); w, d, ns = _T[(s, b)]; tape[p] = w; p += d; s = ns; t += 1
        lo = min(lo, p)
        if p > hi:
            hi = p
            if s == 'B':
                seen += 1
                if seen == nrec:
                    return t, "".join(str(tape.get(i, 0)) for i in range(lo, hi))


def kind(before):
    if before.tail != TAIL:
        return "birth-tail"
    if any(l not in WIDX for l in before.lit[1:]):
        return "compound"
    return "left-end " + before.lam if True else ""


if __name__ == "__main__":
    N = int(sys.argv[1]); LOG = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 5
    t, s0 = first_record()
    st = from_string(s0)
    kinds = collections.Counter(); comp = collections.Counter()
    t0 = time.time()
    for i in range(N):
        before = st
        st, k, f = step_pass(st)
        t += k
        if not f:
            kd = kind(before)
            if kd.startswith("short") or kd == "compound" or (kd.startswith("left") and before.lam not in ("111111",)):
                pass
            kinds[kd] += 1
            for l in before.lit[1:]:
                if l not in WIDX:
                    comp[l] += 1
        if (i + 1) % LOG == 0:
            print(f"pass {i+1} step {t} walls {len(st.lit)-1} {st}  [{time.time()-t0:.0f}s]", flush=True)
    print("kinds", dict(kinds))
    print("compound literals seen (pass-weighted):", len(comp))
    for l, c in comp.most_common(40):
        print(" ", l, c)
