"""Random words with runs of 1s of given residues mod 4 and single 0s: apply P up to 200 times, report halts and
the residues of the words reached.  usage: python3 iterP.py MACHINE INNER_RESIDUES LAST_RESIDUES TRIALS
(e.g. 1,2 2 2000 for L1)."""
import sys
import random
import re
import collections
from trip import Trip


def sig(W):
    s = ''.join(map(str, W)).strip('0')
    z = tuple(sorted(set(len(x) for x in re.findall('0+', s))))
    o = [len(x) for x in re.findall('1+', s)]
    return z, tuple(sorted(set(x % 4 for x in o[:-1]))), o[-1] % 4 if o else None


if __name__ == '__main__':
    m = sys.argv[1]
    inner = [int(x) for x in sys.argv[2].split(',')]
    last = [int(x) for x in sys.argv[3].split(',')]
    tr = Trip(m)
    res, sigs, ex = collections.Counter(), collections.Counter(), []
    for t in range(int(sys.argv[4])):
        W = []
        for i in range(random.randint(2, 14)):
            W += [1] * (4 * random.choice([0, 0, 0, 1, 1, 2, 3]) + random.choice(inner)) + [0]
        W = bytes(W + [1] * (4 * random.randint(0, 2) + random.choice(last)))
        for it in range(200):
            r, W2 = tr.run(W)
            if r != 'ret':
                res[r] += 1
                if r == 'halt' and len(ex) < 3:
                    ex.append(''.join(map(str, W)))
                break
            W = W2
            sigs[sig(W)] += 1
        else:
            res['200 returns'] += 1
    print(dict(res))
    print('(zero runs, inner residues, last residue):', sigs.most_common(8))
    print('halting words:', ex)
