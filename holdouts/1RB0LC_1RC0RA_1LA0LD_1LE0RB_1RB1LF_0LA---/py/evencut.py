"""Why "cursors arrive with an even gap" is not a parity fact (7 December 2026).

1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---.  Run from blank tape to round R (default 200), where the tape is
m | ... (the first run, the budget, is m = 37).  Cut the budget by D pairs (default 2, so 37 -> 35; D even keeps its
parity) and run the rounds on.  The cut tape has the same image as the real one under any abstraction that keeps run
lengths only mod 2 (or keeps lengths exactly only up to 34), yet 137 rounds later its moving cursor reaches a stalled
| 1 "110" with an odd gap ("0" 1 | 1 "110"), and 1111 appears on the tape.

The same happens when the budget is only ever cut by multiples of 16 or 64, every value kept at 20 or more, so
abstractions that keep run lengths mod 2^k (k <= 6) cannot prove the lemma either (`mod`).

usage: python3 evencut.py [R [D [ROUNDS]]]       exit code 0 when the odd arrival is reproduced
       python3 evencut.py mod Q SEEDS ROUNDS     random runs whose budget is cut by multiples of Q (at rounds m | ...,
                                                 probability 0.2, keeping m >= 20); prints the runs with an odd
                                                 arrival and their cuts (round, before, after); exit code 1 on a halt
"""
import random
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tok import Sim, SEP, cells, show, round_
from scan import segs


def odd_arrival(t):
    """The moving (first) cursor "0" with an odd gap of at most 4 pairs before a stalled | 1 "110"."""
    g = segs(t)
    for i, x in enumerate(g):
        if type(x) is str and x[0] == '"':
            return (x == '"0"' and type(g[i + 1:i + 2] and g[i + 1]) is int and g[i + 1] <= 4 and g[i + 1] % 2 == 1
                    and g[i + 2:i + 5] == ['|', 1, '"110"'])
    return False


def main(R=200, D=2, N=400):
    s = Sim()
    while s.rounds < R: s.explicit()
    t = s.toks
    assert type(t[0]) is list and t[1:5] == SEP, 'the tape at round R must be  m | ...'
    m = t[0][0]; assert D % 2 == 0 and m - D >= 1
    u = [list(x) if type(x) is list else x for x in t]; u[0][0] = m - D
    print(f'round {R}: budget {m} cut to {m - D}')
    seen1111 = None
    for r in range(1, N + 1):
        u, _ = round_(u)
        if u is None: print('halt after', r, 'rounds'); return 0
        if odd_arrival(u): print(f'odd arrival after {r} rounds:', show(u, 120)); arr = r
        if '1111' in cells(u) and seen1111 is None:
            seen1111 = r; print(f'1111 after {r} rounds:', show(u, 120)); return 0
    return 1


def cmd_mod(Q, seeds, R, p=0.2, kmin=20):
    hits = halts = 0
    for seed in range(seeds):
        rng = random.Random(seed); s = Sim(); cuts = []; odd = False
        while not s.halted and s.rounds < R and len(s.toks) < 3000:
            t = s.toks
            if odd_arrival(t): odd = True; break
            if t and type(t[0]) is list and t[1:5] == SEP and t[0][0] >= kmin + Q and rng.random() < p:
                d = Q * rng.randint(1, (t[0][0] - kmin) // Q); cuts.append((s.rounds, t[0][0], t[0][0] - d)); t[0][0] -= d
            if not s.jump_if(): s.explicit()
        halts += s.halted
        if odd or s.halted:
            hits += odd
            print(seed, 'HALT' if s.halted else 'odd arrival', 'at round', s.rounds, 'cuts', cuts, flush=True)
    print(f'Q={Q}: {hits} of {seeds} runs with an odd arrival, {halts} halts')
    return 1 if halts else 0


if __name__ == '__main__':
    if sys.argv[1:2] == ['mod']:
        sys.exit(cmd_mod(*[int(x) for x in sys.argv[2:5]]))
    a = [int(x) for x in sys.argv[1:]]
    sys.exit(main(*a))
