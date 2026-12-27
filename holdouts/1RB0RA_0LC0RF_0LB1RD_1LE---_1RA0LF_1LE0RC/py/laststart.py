"""The start of the last stage: from the end of the countdown to the translated cycler (26 December 2026).

Replays rounds 1 to N of the countdown with py/rounds.py (default N = 5).  After each round it takes the exact wall,
leaves 1, 2 or 3 words of the binary count (every choice of digits), puts a stand-in block of 300 words of 10100 in
front and runs c/laststart.c for 3*10^7 steps: either the countdown goes on, or it ends and the rewrite of the block
becomes the translated cycler of c/frontcycle.c.  Prints when, the near misses on the way and how far right of the
block the head went.  Then the same check on the real run from blank tape, whose third rebuild ends with a last stage
(the cycler from step 4,452,372 on).

usage: python3 laststart.py [N]       (N = 5: about 5 minutes)
"""
import contextlib
import io
import itertools
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rounds as R  # noqa: E402

EXE = os.path.join(tempfile.gettempdir(), 'laststart_114265')
B = 300


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    subprocess.run(['gcc', '-O2', '-o', EXE, os.path.join(HERE, '../c/laststart.c')], check=True)
    with contextlib.redirect_stdout(io.StringIO()):
        _, _, W = R.sc.main()
    state = ('0' + '01101' * R.START_STANDIN + W, 0, 'C')
    ended = 0
    for n in range(1, N + 1):
        with contextlib.redirect_stdout(io.StringIO()):
            res = R.one_round(*state, log=lambda m: None)
        assert res[0] == 'next'
        state = res[1]
        t, h, st = state
        q = R.leadbits(t)
        for k in (1, 2, 3):
            for digits in itertools.product('01', repeat=k):
                new = ''.join('11010' if d == '1' else '10100' for d in digits)
                with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
                    f.write(f'0{"10100" * B}{new}{t[1 + 5 * q:]}\n{h - 5 * q + 5 * B + 5 * k} {st}\n')
                out = subprocess.run([EXE, f.name, str(1 + 5 * B), '3e7'], capture_output=True, text=True).stdout.strip()
                os.unlink(f.name)
                ended += out.startswith('front')
                print(f'wall after round {n}, count {"".join(digits)}: {out}', flush=True)
    print(f'{ended} countdowns ended')
    out = subprocess.run([EXE, 'blank', '0', '6e6', '4436000'], capture_output=True, text=True).stdout.strip()
    print(f'real run from blank tape, from step 4,436,000 on (cells relative to the start cell): {out}')


if __name__ == '__main__':
    main()
