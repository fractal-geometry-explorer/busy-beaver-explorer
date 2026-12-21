"""Era words of the marker map of 1RB1LE_..._---1RC.  The run shows regimes: at odd L the hub
C(L) = [1, 2^L - c, K - 4L] (K = 2^(8+r) + 5 within regime r).  For each era C(L) -> next hub of that form, print
the branch word with doubling counts written relative to L (L+1, L-3, ...) when within 30 of L, else absolute,
and run-length coded.  Two eras with the same word follow the same branches."""
import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py')
from map import F
N = int(float(sys.argv[1])); lo = int(sys.argv[2]) if len(sys.argv) > 2 else 0
G = [1, 1, 1]; word = []; d = 0; cur = None
LAST = [None]
def is_entry(G):
    if len(G) == 3 and G[0] == 1 and G[2] < 2 ** 20 and G[1].bit_length() > 40 and G[1].bit_length() != LAST[0]:
        LAST[0] = G[1].bit_length()
        return True
    return False
def rel(j, L):
    return ('L%+d' % (j - L)) if abs(j - L) <= 30 else str(j)
def rle(ws):
    out = []; i = 0
    while i < len(ws):
        j = i
        while j < len(ws) and ws[j] == ws[i]: j += 1
        out.append(ws[i] + ('^%d' % (j - i) if j - i > 1 else '')); i = j
    return ' '.join(out)
for it in range(N):
    if is_entry(G):
        L = G[1].bit_length()
        if cur is not None and cur[0] >= lo:
            w = rle(word)
            print('L=%d K=%d c=%d n0=%d len=%d:' % (cur[0], cur[2] + 4 * cur[0], cur[1], cur[2], len(word)), w if len(w) < 900 else w[:450] + ' ... ' + w[-450:], flush=True)
        cur = (L, 2 ** L - G[1], G[2]); word = []; d = 0
    k, m = G[0], G[1]
    if m >= k + 2: d += 1
    else:
        lab = ('P' if m == k + 1 else ('o' if (k - m) % 2 else 'e')) if len(G) == 2 else ('T' if m <= k else 'Q')
        if cur: word.append('[%s%s]' % (rel(d, cur[0]), lab))
        d = 0
    G = F(G)
