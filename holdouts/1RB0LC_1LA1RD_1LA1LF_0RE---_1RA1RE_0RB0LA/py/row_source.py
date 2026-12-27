"""row_source.py : where does the row of stuck_walls.py come from, and when does the last wall of a bunch meet it?

    python3 row_source.py                   about 4 minutes: 5,000,000 tokens of the run of state A
    python3 row_source.py A 25000000        so many tokens: about 15 minutes

A bunch is what the left end does between two rests, 0 meeting 1 again and again: steps "number.token".  PLAIN is the bunch that comes up most.
1. The run.  How often are walls of a bunch PLAIN the arrival START at the right end (behind it the token 1 and the end at rest, 0101)?  If the next bunch is PLAIN too, and the
   arrival after its first one is a single wall, does the first wall of the bunch after that become a long token by the way of ROW?  By the kind of that bunch.
2. Test tapes: PLAIN three times with rests of 2, a rest of g, two walls sent next to each other, a rest of n, and one more bunch.  How long is the ladder with number 2?
"""
import os
import subprocess
import sys
import tempfile
from bisect import bisect_right
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from ladders import steps
from stuck_walls import TWICE
from token_run import build

PLAIN, TWO = '0.0 1.0 0.0 2.0 1.0 0.0 1.0 0.0 1.0', '0.2 1.1 1.0'
START = '01000101001010101010101010010110 0 1 0101'
WAY = [TWICE, '010001000100', '01000100101010101010101010', '010110100100101010101010101010', '0100']
# the tokens for PLAIN three times with rests of 2
THREE = [1] * 20 + [0, 1] * 2 + [1, 0] * 3 + [1, 1, 1, 0, 0, 1] * 2 + [1, 0] + [1, 1, 1, 0, 0, 1] * 2 + [1, 0]


def lines(program, start, tokens, what):
    return subprocess.run([program, start, str(tokens), what], capture_output=True, text=True, check=True).stdout.splitlines()[:-1]


def bunches(found):
    """(rest before it, token at which it starts, its steps)"""
    taken, rest, start, bunch, rows = 0, 0, 0, [], []
    for j, z, often in found:
        if (j, z) == (0, 1):
            if bunch:
                rows.append((rest, start, ' '.join(bunch)))
            bunch, rest, start = [], often, taken + often
        else:
            bunch.append(f'{j}.{z}' + (f'^{often}' if often > 1 else ''))
        taken += often
    return rows


def kind(bunch):
    return 'a single wall first' if bunch.startswith('0.0 1.0') else TWO if bunch == TWO else 'other'


def the_run(program, state, tokens):
    with ThreadPoolExecutor(3) as pool:
        jobs = [pool.submit(steps, program, state, tokens), pool.submit(lines, program, state, tokens, 'sent'), pool.submit(lines, program, state, tokens, 'long')]
        rows, arrivals, long = (job.result() for job in jobs)
    rows = bunches(rows)
    starts = [row[1] for row in rows]
    arrivals = [(int(sent), walls) for sent, _, _, _, walls in (line.split(' ', 4) for line in arrivals)]
    changed = sorted(int(t[0]) for t in map(str.split, long) if t[2:] == WAY)
    print(f'{len(rows):,} bunches, {sum(row[2] == PLAIN for row in rows)} of them PLAIN; {len(changed)} long tokens by the way of ROW')
    seen, hits, missed, used = Counter(), Counter(), [], set()
    for i, (sent, walls) in enumerate(arrivals[:-2]):
        k = bisect_right(starts, sent) - 1
        if walls != START or k + 2 >= len(rows) or rows[k][2] != PLAIN:
            continue
        seen['START'] += 1
        if rows[k + 1][2] != PLAIN or not arrivals[i + 2][1].startswith('010110 '):
            continue
        rest, start, bunch = rows[k + 2]
        what = kind(bunch) + (' after an odd rest' if rest % 2 else ' after an even rest')
        # the bunch must have come through as well: one of its walls or a later one has arrived
        if arrivals[-1][0] < start + 20:
            continue
        good = [x for x in changed if start < x <= start + 4]
        seen[what] += 1
        hits[what] += bool(good)
        used.update(good)
        if not good:
            missed.append((start, rest, bunch[:30]))
    print(seen.pop('START'), 'times START from PLAIN; then PLAIN, a single wall, and')
    for what, many in sorted(seen.items()):
        print(f'  {what}: {hits[what]} of {many}')
    print('missed:', [m for m in missed if m[2].startswith('0.0 1.0') or m[2] == TWO])
    print('long tokens from elsewhere:', [x for x in changed if x not in used])


def test_tape(program, folder, g, n):
    """tokens in the ladder with number 2, 0 for none"""
    row = THREE + [1] * (g + 5) + [2] + [1] * (n + 2) + [2] + [1] * 20
    name = os.path.join(folder, f'{g}_{n}')
    with open(name, 'w') as f:
        f.write(' '.join(map(str, row + [1] * 300)))
    found = steps(program, name, 9 * (len(row) + 300))
    assert [(rest, bunch) for rest, _, bunch in bunches(found)[1:5]] == [(2, PLAIN), (2, PLAIN), (g, TWO), (n, TWO)], (g, n)
    return max((often for j, z, often in found if (j, z) == (2, 1)), default=0)


def main():
    state, tokens = (sys.argv[1], int(sys.argv[2])) if len(sys.argv) > 2 else ('A', 5000000)
    with tempfile.TemporaryDirectory() as folder:
        program = build('token_run', folder)
        for rests in (19, 39, 59, 79, 119, 159), (20, 40, 60, 80, 120, 160):
            print('test tapes: ladder for a rest g before the two walls and n after them, n =', *rests)
            for g in (26, 46, 66, 106, 166, 226, 326, 27, 67, 167):
                print(f'  g = {g}:', *(test_tape(program, folder, g, n) for n in rests))
        print(f'run of state {state}, {tokens:,} tokens:', end=' ')
        the_run(program, state, tokens)


if __name__ == '__main__':
    main()
