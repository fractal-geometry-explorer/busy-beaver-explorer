"""Print the visits of the clock end: t, L, the word as run lengths of 1s split by single 0s (0-runs shown as '|0^n|')."""
import sys, os
R02 = "/home/user/busy-beaver-explorer/holdouts/R02-clock-word/py"
sys.path.insert(0, R02)
import clockx  # registers derived machines
import clock

def tok(W):
    out = []; i = 0; n = len(W)
    while i < n:
        if W[i] == 1:
            j = i
            while j < n and W[j] == 1: j += 1
            out.append(str(j - i)); i = j
        else:
            j = i
            while j < n and W[j] == 0: j += 1
            if j - i > 1: out.append("|0^%d|" % (j - i))
            elif i == 0: out.append("_")
            i = j
    return ".".join(out)

if __name__ == "__main__":
    m = sys.argv[1]; lim = float(sys.argv[2]); width = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    h = clock.Hybrid(m)
    for t, L, W in h.visits(int(lim)):
        if t == "HALT":
            print("HALT", L); break
        s = tok(W)
        print(t, L, len(W), s[:width])
