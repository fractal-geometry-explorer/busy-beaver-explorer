"""Round cascade (No round's cascade halts at the word's right end): runs of the visit law from random clean words.

A word is 10 followed by L random tokens 000, 100, 1010 (the tokens every round leaves left of its stop,
lean/Shift.lean of 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---). Each word is run with visseed for R top visits
(one per round for A1 = 1LD, two for A1 = 0LB); halts and visits to 1011 are listed.

    gcc -O2 -o visseed tools/lemmaodds/visseed.c
    python3 tools/lemmaodds/cascade_seeds.py ./visseed MACHINE R N L SEED
"""
import random, subprocess, sys
exe, m, R, N, L, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
rnd = random.Random(seed)
ws = ['10' + ''.join(rnd.choice(['000', '100', '1010']) for _ in range(L)) for _ in range(N)]
for w in ws:
    p = subprocess.run(['bash', '-c', 'ulimit -s unlimited; EV=1 %s %s %d /dev/null %s' % (exe, m, R, w)], capture_output=True, text=True)
    ev = [l.split()[1] for l in p.stderr.split('\n') if l.startswith('E1011')]
    print(w, p.returncode, p.stdout.strip(), 'EV', ','.join(ev), flush=True)
