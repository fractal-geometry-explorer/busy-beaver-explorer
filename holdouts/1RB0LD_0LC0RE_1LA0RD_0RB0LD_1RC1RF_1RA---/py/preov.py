"""The tape just before each overflow of the far run (one line per left-end position).

usage: python3 py/preov.py /mnt/project-files/jobs/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA----longp2-far2/gen/<newest>/state.pkl > preov.txt

The job's log holds a `T` line (step, leftmost cell, head, state, E1 count, cells) after every jump; a jump ends just
before an overflow.  Several jumps can end with the same left end (the accelerator's short jumps around 5.4e279 and
8.2e475); the last one before the left end moves is the tape right before that overflow.  Output: those T lines,
oldest first (2,354 lines for the run to 8.9e1348).  `c/settle.c`, `c/sig.c`, `c/lp2full.c`, `c/transient.c` read this file.
Works for any blockjump job with T lines, e.g. `…-no111-far` (472 lines, to 5.41e279; used by py/transient/)."""
import pickle
import sys

# the job's own src folder (the pickle holds its classes): <job>/gen/<gen>/state.pkl -> <job>/src
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(sys.argv[1])))), 'src'))
st = pickle.load(open(sys.argv[1], 'rb'))
last = {}
order = []
for line in st['log']:
    if line.startswith('T '):
        lo = int(line.split()[2])
        if lo not in last:
            order.append(lo)
        last[lo] = line
for lo in order:
    print(last[lo])
