"""Check the hypothesis of never_halts_of_shape (lean/Safe.lean) for the first rounds: every round word is a row of
tokens 1010, 100, 010, 110 with at most one defect 10, 0 or 1, followed by blank tape.

Usage: python3 shapeall.py N   (rounds 0..N-1; round 0 is blank tape, the empty row)
"""
import sys
from rounds import rounds
G = ['1010', '100', '010', '110']
def defects(w):
    """Fewest defects in a reading of w (then blank tape) as tokens and defects; 0 for blank tape."""
    w = w.rstrip('0')
    if not w: return 0
    s = w + '00'; n = len(s); INF = 9; best = [INF] * (n + 1); best[0] = 0
    for i in range(n):
        if best[i] >= INF: continue
        for t in G:
            if s.startswith(t, i): best[i + len(t)] = min(best[i + len(t)], best[i])
        for d in ('10', '0', '1'):
            if s.startswith(d, i): best[i + len(d)] = min(best[i + len(d)], best[i] + 1)
    return min(best[n], min(best[i] for i in range(len(w), n + 1)))
if __name__ == '__main__':
    N = int(sys.argv[1])
    bad = [k for k, t, w in rounds(N) if defects(w) > 1]
    print('rounds 0..%d with more than one defect:' % (N - 1), len(bad), bad[:10])
