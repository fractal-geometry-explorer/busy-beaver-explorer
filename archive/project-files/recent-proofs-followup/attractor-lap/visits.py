"""print the tape at the moments the head is at one end of the tape (stack on that side empty), exact (wordsim)."""
import sys, time
from wordsim import Sim, Halt
def visits(m, words, side, maxvis, state=None):
    s = Sim(m, words)
    prev = True; n = 0
    try:
        while n < maxvis:
            s.step()
            e = not (s.L if side == 'L' else s.R) and (state is None or s.q == state)
            if e and not prev:
                n += 1
                yield s
            prev = e
    except Halt:
        print('HALT at step', s.steps, s.show(400)); return
if __name__ == '__main__':
    m, words, side, n = sys.argv[1], sys.argv[2].split(','), sys.argv[3], int(float(sys.argv[4]))
    st = ord(sys.argv[5]) - 65 if len(sys.argv) > 5 and sys.argv[5] != '-' else None
    every = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    t0 = time.time()
    for i, s in enumerate(visits(m, words, side, n, st)):
        if i % every == 0:
            print(i, s.steps, 'jumps', s.njumps, 'plain', s.nplain, '%.0fs' % (time.time() - t0), '|', s.show(), flush=True)
