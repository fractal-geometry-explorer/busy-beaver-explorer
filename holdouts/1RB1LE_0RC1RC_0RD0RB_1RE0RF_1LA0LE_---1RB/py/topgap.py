"""Why every epoch since A = 40241 has deficit 0 (A' = 3A + 2): how the top gap ends.

After the epoch with top countdown A the erase leaves a gap of 2A + 2 zeros and a block of 6A + 1 ones. For each
epoch this prints (from the exact run of msim.py):

  - the first gap jump on that gap: the leaf that uses it first (its middle run a and right run b) and the zeros;
  - the last gap of the refill that runs out before its leaf is done: the leaf's a (and a/A), the zeros left when
    the jump stops (6 = a round boundary: the leaf eats the block that follows, the deficit; 8 or 10: the block is
    spawned as a new unit) and the rounds the leaf still owes.

and then the chain of gap jumps on the top gap itself: for each, the zeros used between jumps that are not whole
rounds (the overhead of a death or a spawn), the leaf's a and the rounds it makes.

Usage:  python3 topgap.py STEPS      (2e18 takes about 2 minutes)
"""
import sys
import msim

def main(maxsteps):
    ev = []
    def log(kind, steps, A, b, n, k):
        if k >= 1: ev.append((kind, steps, A, b, n, k))
    msim.LOG = log
    ep = msim.epochs(maxsteps, out=lambda *a: None)
    msim.LOG = None
    print('%12s %12s %5s | %-32s | %s' % ('A', "A'", 'd', 'first leaf on the top gap (a, b, zeros)',
                                         'last gap end: leaf a, a/A, zeros left, rounds owed'))
    for e in range(len(ep) - 1):
        st, A = ep[e][1], ep[e][2]; st2, A2 = ep[e + 1][1], ep[e + 1][2]
        L = [x for x in ev if st < x[1] < st2]
        first = next((x for x in L if x[0] == 'gap' and x[4] > A), None)
        ends = [x for x in L if x[0] == 'gap' and x[5] < x[2]]
        f = '(%d, %d, %d)' % (first[2], first[3], first[4]) if first else '-'
        if ends:
            x = ends[-1]
            g = '%d, %.3f, %d, %d' % (x[2], x[2] / A, x[4] - 6 * x[5], x[2] - x[5])
        else: g = '-'
        print('%12d %12d %5d | %-32s | %s' % (A, A2, 3 * A + 2 - A2, f, g))
    print()
    print('the top gap, jump by jump: overhead zeros : leaf a / rounds made')
    for e in range(len(ep) - 1):
        st, A = ep[e][1], ep[e][2]; st2 = ep[e + 1][1]
        rem = 2 * A + 2; ch = []
        for kind, s_, a, b, n, k in ev:
            if kind == 'gap' and st < s_ < st2 and 0 <= rem - n < 200:
                ch.append('%d:%d/%d' % (rem - n, a, k)); rem = n - 6 * k
        print('%12d  %s  | zeros left %d' % (A, ' '.join(ch), rem))

if __name__ == '__main__':
    main(float(sys.argv[1]) if len(sys.argv) > 1 else 1e15)
