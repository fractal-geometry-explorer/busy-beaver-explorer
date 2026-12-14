"""The gap counter of lean/Counter.lean (`bounceM`, the non-fallback part of lean/Hybrid.lean's hybrid model) run as
far as it goes exactly (14 December 2026, brainstorm-50-dec14 item 31).

Each step is model.py's `jump` (a run of ternary decrements at once, exact) and then one `bounce`; no periodic
extrapolation (unlike `model.py far`).  Stops at the first `stuck` (the hybrid model would fall back to machine
steps there) or `halt`.

    python3 py/hybrid_far.py SECONDS
"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model  # noqa: E402


def main(T):
    g = model.norm([[x, 1] for x in model.START]); nb = 0; nm = 0; t0 = time.time(); last = t0
    while time.time() - t0 < T:
        D, g2 = model.jump(g)
        r = model.bounce(g2)
        if isinstance(r, str):
            print(r.upper(), 'after', nb + D, 'bounces', g2[:20], flush=True)
            return
        nb += D + 1; nm += 1; g = r
        if time.time() - last > 120:
            last = time.time()
            print(f'{time.time() - t0:.0f}s bounces {nb} macro steps {nm} list {len(g)}', flush=True)
    print('no stuck and no halt in', nb, 'bounces;', nm, 'macro steps; list', len(g), g[:8], flush=True)


if __name__ == '__main__':
    main(float(sys.argv[1]))
