"""The overflow excursion of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA, checked against the run.

At step 874,896,317 the carry runs through every digit to the left end.  On that pass the head converts the whole
tape on its way left (each W = 01011111 becomes a block of period 8, each digit a different block).  The counter
then starts again at the left end, with its end at the front of the converted region: for 234 million steps the
head does not reach the right end, and the next B-right moment is at step 1,109,372,282.

This script reads the moments when the head, in state B, reaches a new rightmost position after the excursion
starts (tools/c/frontrun.c), reads the tape left of the head with pass_rules.tokens, and checks that one such moment
to the next follows the pass rules of pass_rules.py with the end "2.3 W0 1.0", where the last run grows by one every
pass (as for the end 3.0 -> 1.0).  The exceptions are the moments when the front meets an old digit.

usage: gcc -O2 -o /tmp/frontrun tools/c/frontrun.c
       python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/excursion.py
"""
import subprocess
from collections import Counter
from pass_rules import M, tokens, predict

START, STOP = 874896318, 1109372282


def predict_front(x):
    if x[-3:] != ['2.3', 'W0', '1.0']:
        return None
    y = predict(x[:-3] + ['3.0'])
    return None if y is None else y[:-1] + ['2.3', 'W0', '1.0']


def main():
    p = subprocess.Popen(['/tmp/frontrun', M, str(START), str(STOP)], stdout=subprocess.PIPE, text=True)
    prev, ok, exc = None, 0, []
    for line in p.stdout:
        cur = (int(line.split()[0]), tokens(line))
        if prev:
            if predict_front(prev[1]) == cur[1]:
                ok += 1
            else:
                exc.append((prev, cur))
        prev = cur
    print('front moments:', ok + len(exc) + 1, ' passes following the rules:', ok, ' exceptions:', len(exc))
    kinds = Counter((' '.join(x[-4:]), ' '.join(y[-4:])) for (_, x), (_, y) in exc)
    for (a, b), n in sorted(kinds.items(), key=lambda kv: -kv[1]):
        print('%3d  ...%s  ->  ...%s' % (n, a, b))


if __name__ == '__main__':
    main()
