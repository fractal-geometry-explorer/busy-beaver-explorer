"""DP alignment of drift lists at consecutive left-end events.  Each new drift is matched to a contiguous range of
old drifts (sum within SL), or is 'other' (one-to-one, unexplained), or inserted/deleted.  usage: align2.py PKL [v]"""
import sys, pickle, collections
SL = 80; BIG = 10 ** 6; G = 8
D = lambda l: [l[i + 1] - 5 * l[i] for i in range(len(l) - 1)]
def align(a, b):
    n, m = len(a), len(b)
    INF = float("inf")
    f = [[INF] * (m + 1) for _ in range(n + 1)]; bk = [[None] * (m + 1) for _ in range(n + 1)]
    f[0][0] = 0
    for i in range(n + 1):
        for j in range(m + 1):
            c = f[i][j]
            if c == INF: continue
            if j < m:
                s = 0
                for e in range(i, min(n, i + G)):
                    s += a[e]; o = b[j] - s
                    if abs(o) <= SL:
                        cc = c + (0 if o == 0 else 1) + (e - i)
                        if cc < f[e + 1][j + 1]: f[e + 1][j + 1] = cc; bk[e + 1][j + 1] = ("grp", i, e, o)
                if i < n and c + BIG < f[i + 1][j + 1]: f[i + 1][j + 1] = c + BIG; bk[i + 1][j + 1] = ("other", i, i, None)
                if c + BIG < f[i][j + 1]: f[i][j + 1] = c + BIG; bk[i][j + 1] = ("ins", i, i - 1, None)
            if i < n and c + BIG < f[i + 1][j]: f[i + 1][j] = c + BIG; bk[i + 1][j] = ("del", i, i, None)
    out = []; i, j = n, m
    while i or j:
        k = bk[i][j]; out.append((k[0], k[1], k[2], j - 1 if k[0] != "del" else None, k[3]))
        if k[0] == "del": i -= 1
        elif k[0] == "ins": j -= 1
        else: i = k[1]; j -= 1
    return out[::-1]
if __name__ == "__main__":
    top = pickle.load(open(sys.argv[1], "rb"))["top"]
    kinds = collections.Counter(); offs = collections.Counter()
    for e in range(1, len(top)):
        a, b = D(top[e - 1]), D(top[e])
        for k, i0, i1, j, o in align(a, b):
            if k == "grp" and i0 == i1 and o == 0: continue
            if j is None: tag = "del"
            else:
                fb = len(b) - 1 - j
                tag = "tail" if fb < 3 else ("head" if j < 1 else "mid")
            kk = k if k != "grp" else ("sum%d" % (i1 - i0 + 1) if i1 > i0 else "shift")
            kinds[(kk, tag)] += 1
            if tag == "mid" and k == "grp": offs[(kk, o)] += 1
            if len(sys.argv) > 2 and tag == "mid" and k != "grp":
                print(e, k, "j", j, "of", len(b), "new", b[j] if j is not None else None)
    print(sorted(kinds.items()))
    print(sorted(offs.items()))
