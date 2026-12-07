"""What a long P2 does when the left counter is (nearly) full (computed).

usage: python3 py/fullchain_halt.py   (builds c/sweeptrace.c into /tmp)

Takes the machine's tape at the long P2 2.7*10^4 steps after the checkpoint at 2.0*10^604
(py/blockjump/results/longp2_tape_2e604.txt: head index, state, steps, tape), reads the tape left of the window as
the chain of chain_check.py --full, sets digits, rebuilds the tape and runs the machine 3*10^6 steps.  For the
counter all ones, then with its lowest 1..6 digits 0, each with the left end `1 0` and with a blank end."""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from chain_check import encs, full, threshold  # noqa: E402
from longp2_levels import parse  # noqa: E402

exe = '/tmp/sweeptrace122751'
subprocess.run(['gcc', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'sweeptrace.c')], check=True)
p, st, _t, s = open(os.path.join(HERE, 'blockjump', 'results', 'longp2_tape_2e604.txt')).read().split()
p = int(p)
left = s[:p]
rs, rest = full(*parse(left.lstrip('0')))
dig = [i for i, r in enumerate(rs) if isinstance(r, tuple)]
for nz in range(7):
    for end in ['10', '']:
        rsf = [(r[0], 1) if isinstance(r, tuple) else r for r in rs]
        for k in dig[:nz]:
            rsf[k] = (rsf[k][0], 0)
        tape = encs(rsf, end) + '1101'
        tape = '0' * (len(left) - len(tape)) + tape + s[p:]
        with open('/tmp/fullchain122751.txt', 'w') as f:
            f.write('%d %s\n%s\n' % (p, st, tape))
        out = subprocess.run([exe, '/tmp/fullchain122751.txt', '3000000'], capture_output=True, text=True).stdout
        halt = [l for l in out.split('\n') if l.startswith('HALT')]
        print('lowest %d digits 0, left end %-4r: calls to overflow %d, %s'
              % (nz, end or 'blank', threshold(rsf), halt[0] if halt else 'no halt in 3e6 steps'))
