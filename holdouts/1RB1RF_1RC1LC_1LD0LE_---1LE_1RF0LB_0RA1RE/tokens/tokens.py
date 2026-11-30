"""The tape at real checkpoints of the run, as tokens and zones, for the explainer page.

usage: python3 tokens.py SNAPS.txt OUT.json

SNAPS.txt is the output of leftsnap.c (one line per checkpoint: "STEPS STATE HEAD LO HI cells", taken the first time
after the checkpoint that the head extends the visited cells on the left, so just after a full leftward sweep).
A token is a maximal word with no 00, written by its run lengths of 1s (1.1.7 = 1 0 1 0 1111111); tokens are separated
by 00 (other runs of 0s are kept). A zone is a run of 5 or more copies of one word of up to 10 tokens, covering at
least 10 tokens, found greedily from the left (longest cover first, then the shortest word).
"""
import json, re, sys, collections

NAMED = ["1.1", "1.1.7", "1.1.7.7", "1.1.5", "1.5", "1.1.7.5.7", "1.1.7.5"]  # a b c d e f g (a-d as in left-end/)
MINK, MINCOVER, MAXP = 5, 10, 10


def split(cells):
    s = cells.lstrip("0"); lead = len(cells) - len(s)
    toks = []
    for m in re.finditer(r"(1(?:0?1)*)(0*)", s):
        toks.append((".".join(str(len(r)) for r in m.group(1).split("0")), len(m.group(2))))
    return lead, toks


def zones(seq, breaks):
    """seq: token letters; breaks: set of indices i where the separator after token i is not 00."""
    out, i, n = [], 0, len(seq)
    while i < n:
        best = None
        for p in range(1, MAXP + 1):
            w = seq[i:i + p]
            if len(w) < p or any(i + j in breaks for j in range(p - 1)):
                continue
            if p > 1 and all(c == w[0] for c in w):
                continue
            k = 1
            while seq[i + k * p:i + (k + 1) * p] == w and not any(i + k * p - 1 + j in breaks for j in range(p)):
                k += 1
            if k >= MINK and k * p >= MINCOVER and (best is None or k * p > best[0] * best[1]):
                best = (k, p)
        if best:
            k, p = best
            out.append([i, k * p, seq[i:i + p], k]); i += k * p
        else:
            i += 1
    return out


def canon(w):
    return min(w[r:] + w[:r] for r in range(len(w)))


def main(src, dst):
    rows = [l.split() for l in open(src) if "HALT" not in l]
    count = collections.Counter()
    for r in rows:
        for t, _ in split(r[5])[1]:
            count[t] += 1
    letters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    order = NAMED + [t for t, _ in count.most_common() if t not in NAMED]
    name = {t: letters[i] for i, t in enumerate(order)}
    snaps, cover = [], collections.Counter()
    for st, S, h, lo, hi, cells in rows:
        lead, toks = split(cells)
        seq = "".join(name[t] for t, _ in toks)
        breaks = {i for i, (_, z) in enumerate(toks) if z != 2 and i < len(toks) - 1}
        enc = "".join(name[t] + ("" if z == 2 or i == len(toks) - 1 else "(%d)" % z) for i, (t, z) in enumerate(toks))
        zs = zones(seq, breaks)
        for z in zs:
            cover[canon(z[2])] += sum(len(toks[j][0].split(".")) - 1 + sum(map(int, toks[j][0].split("."))) + 2
                                      for j in range(z[0], z[0] + z[1]))
        snaps.append({"step": int(st), "state": S, "lo": int(lo), "hi": int(hi), "lead": lead,
                      "trail": toks[-1][1] if toks else 0, "toks": enc, "zones": zs})
    out = {"machine": "1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE",
           "source": "holdouts/1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/tokens/ (leftsnap.c, tokens.py)",
           "tokens": {name[t]: t for t in order if t in count},
           "words": [w for w, _ in cover.most_common()], "snaps": snaps}
    json.dump(out, open(dst, "w"), separators=(",", ":"))


if __name__ == "__main__":
    main(*sys.argv[1:3])
