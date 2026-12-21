"""Align drift lists of consecutive left-end events: which new drifts are old ones, sums of a contiguous old range
(+ offset), or other. usage: align.py PKL [verbose]"""
import sys, pickle, collections
d = pickle.load(open(sys.argv[1], "rb")); top = d["top"]
D = lambda l: [l[i + 1] - 5 * l[i] for i in range(len(l) - 1)]
SL = 64
kinds = collections.Counter(); offs = collections.Counter(); where = collections.Counter()
def align(a, b):
    """returns list of (kind, i0, i1, j, off) scanning left to right; kind in same/sum/other; tail left over"""
    i = j = 0; res = []
    while i < len(a) and j < len(b):
        if a[i] == b[j]:
            res.append(("same", i, i, j, 0)); i += 1; j += 1; continue
        found = None
        s = 0
        for e in range(i, min(len(a), i + 8)):
            s += a[e]
            if abs(b[j] - s) <= SL and (e > i or True):
                # require next to match too (or end)
                if e + 1 >= len(a) or j + 1 >= len(b) or a[e + 1] == b[j + 1] or abs(a[e+1]-b[j+1]) <= SL:
                    found = (e, b[j] - s); break
        if found:
            e, o = found
            res.append(("sum" if e > i else "shift", i, e, j, o)); i = e + 1; j += 1
        else:
            res.append(("other", i, i, j, None)); i += 1; j += 1
    return res, len(a) - i, len(b) - j
for e in range(1, len(top)):
    a, b = D(top[e - 1]), D(top[e])
    res, ra, rb = align(a, b)
    for k, i0, i1, j, o in res:
        if k == "same": continue
        frombot = len(b) - 1 - j
        tag = "tail" if frombot < 3 else ("head" if j < 1 else "mid")
        kinds[(k, tag)] += 1
        if k in ("sum", "shift") and tag == "mid": offs[(k, i1 - i0 + 1, o)] += 1
        if len(sys.argv) > 2 and tag == "mid" and k != "same":
            print(e, k, tag, "j", j, "of", len(b), "range", i0, i1, "off", o, "new", b[j])
print(sorted(kinds.items()))
print(sorted(offs.items()))
