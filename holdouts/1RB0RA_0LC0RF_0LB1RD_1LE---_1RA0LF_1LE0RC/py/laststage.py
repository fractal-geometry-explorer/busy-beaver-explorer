"""The last stage of the rebuild: what happens when short rounds have eaten the binary count (25 December 2026).

Replays rounds 1 to 5 of the countdown with py/rounds.py, then takes the exact tape after round 5, cuts the binary
count to K words and puts a stand-in block of B words of 10100 in front, and runs the machine (c/laststage.c) for
10^9 steps, counting near misses of the halting pattern.  With K = 2 the countdown ends at once: the block is
turned into fresh 25-cell digits and a new counter starts with a new block of 10110 words.  For blocks of 300 to 304
words, c/frontcycle.c then shows that the front of that rewrite repeats every 817 steps, 25 cells further left, as a
translated cycler, so the rewrite goes the same way for every block length.

usage: python3 laststage.py [K [B ...]]       (default K = 2, B = 60..64, 100, 150, ..., 500; about 12 minutes)
"""
import contextlib
import io
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rounds as R  # noqa: E402

EXE = os.path.join(tempfile.gettempdir(), 'laststage_114265')
FC = os.path.join(tempfile.gettempdir(), 'frontcycle_114265')


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    Bs = [int(x) for x in sys.argv[2:]] or [60, 61, 62, 63, 64, 100, 150, 200, 250, 300, 301, 302, 303, 304, 400, 500]
    subprocess.run(['gcc', '-O2', '-o', EXE, os.path.join(HERE, '../c/laststage.c')], check=True)
    subprocess.run(['gcc', '-O2', '-o', FC, os.path.join(HERE, '../c/frontcycle.c')], check=True)
    with contextlib.redirect_stdout(io.StringIO()):
        _, _, W = R.sc.main()
    state = ('0' + '01101' * R.START_STANDIN + W, 0, 'C')
    for n in range(1, 6):
        with contextlib.redirect_stdout(io.StringIO()):
            res = R.one_round(*state, log=lambda m: None)
        assert res[0] == 'next'
        state = res[1]
        print(f'round {n} replayed', flush=True)
    t, h, st = state
    q = R.leadbits(t)
    new = ''.join(random.Random(1).choice(['11010', '10100']) for _ in range(K))
    for B in Bs:
        t2 = '0' + '10100' * B + new + t[1 + 5 * q:]
        with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
            f.write(f'{t2}\n{h - 5 * q + 5 * B + 5 * K} {st}\n')
        out = subprocess.run([EXE, f.name, '1e9'], capture_output=True, text=True).stdout.strip()
        print(f'block of {B} words, {K} words of the count left: {out}', flush=True)
        if B >= 300:
            out = subprocess.run([FC, f.name, '40000', '100'], capture_output=True, text=True).stdout.strip()
            print(f'    front of the rewrite after step 40,000: {out}', flush=True)
        os.unlink(f.name)


if __name__ == '__main__':
    main()
