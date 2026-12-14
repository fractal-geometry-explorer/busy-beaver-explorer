"""Check the macro map (macro.py) against the exact accelerated run c/segs.c, batch by batch.

usage: python3 macro_check.py [MAXSTEPS] [START]     (default 3e16, start state A; about 20 s and 2 GB of memory)

START = E and START = D are the runs of the same-table siblings 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA and
1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB.  The check takes the first batch from which the map reproduces every
later batch of the run (the entry), and prints it.
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from macro import parse  # noqa: E402


def segs_binary():
    exe = '/tmp/segs_98520'
    src = os.path.join(HERE, '..', 'c', 'segs.c')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(['gcc', '-O2', '-o', exe, src], check=True)
    return exe


def follows(rows, i):
    m = parse(rows[i])
    if m is None:
        return False
    for r in rows[i:]:
        if m.tokens() != r:
            return False
        m.step()
    return m


def main(argv):
    mx = argv[0] if argv else '3e16'
    start = argv[1] if len(argv) > 1 else 'A'
    out = subprocess.run([segs_binary(), mx], env=dict(os.environ, LOG='1', START=start),
                         capture_output=True, text=True).stdout
    lines = [l for l in out.splitlines() if l.startswith('S ')]
    rows = [l.split('|', 1)[1].replace('|end', '').split() for l in lines]
    for i in range(len(rows)):
        m = follows(rows, i)
        if m:
            print('start %s: the macro map reproduces every batch from batch %d (step %s) to %s: %d batches, '
                  '%d pushes, %d continues' % (start, i, lines[i].split()[1], mx, len(rows) - i, m.pushes, m.conts))
            print('  entry:', ' '.join(rows[i]))
            return 0
    print('start %s: no entry found' % start)
    return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
