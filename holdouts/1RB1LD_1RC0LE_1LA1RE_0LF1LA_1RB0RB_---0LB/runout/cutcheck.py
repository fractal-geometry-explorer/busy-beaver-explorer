"""Replay the 53 cut-reserve runs of counter/cut_results.json on the bit model (bsim) and compare.

usage (from this folder):
  gcc -O2 -o bsim bsim.c
  mkdir -p /tmp/cut && python3 ../counter/mkcut.py $(seq -s, 50 66) 0,4,5,6,7 /tmp/cut
  python3 cutcheck.py /tmp/cut
Each run must give the same outcome in the same turn (a halt is reported one turn later by bsim, which counts
the turn in which the machine halts as started).
"""
import json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(HERE, '..', 'counter', 'cut_results.json')))
same = 0
for r in R:
    fn = os.path.join(sys.argv[1], 'init_k%d_r%d.txt' % (r['reach_at_cut'], r['reserve_kept']))
    o = subprocess.run([os.path.join(HERE, 'bsim'), fn, '2000000000'], capture_output=True, text=True).stdout.split()
    pred = 'era change' if o[1] == 'A' else 'halt'
    turn = int(o[5]) - (1 if pred == 'halt' else 0)
    real, rt = r['outcome'], r.get('turns_after_cut')
    if real == pred and rt == turn:
        same += 1; tag = 'same'
    elif real.startswith('no event'):
        tag = 'new (fastturn stopped at %s turns)' % rt
    else:
        tag = 'DIFFERENT'
    print(r['reach_at_cut'], r['reserve_kept'], real, rt, '|', pred, turn, tag)
print(same, 'of', len(R), 'identical')
