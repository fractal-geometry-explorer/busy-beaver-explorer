import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/holdouts/R02-clock-word/py")
import clockx, clock
m = sys.argv[1]; a = float(sys.argv[2]); b = float(sys.argv[3]); w = int(sys.argv[4])
h = clock.Hybrid(m)
for t, L, W in h.visits(int(b)):
    if t == "HALT": print("HALT"); break
    if t >= a:
        print(t, L, len(W), "".join(map(str, W[:w])))
