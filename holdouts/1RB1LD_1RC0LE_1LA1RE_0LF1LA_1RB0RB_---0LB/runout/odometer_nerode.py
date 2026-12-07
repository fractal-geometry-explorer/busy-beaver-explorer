# Myhill-Nerode count of the 2-adic odometer map N -> counter state, reading N's binary digits low first.
# usage: gcc -O2 -o odometer_tick odometer_tick.c && ./odometer_tick 67108864 st.bin && python3 odometer_nerode.py st.bin
# (about 15 s and 1 GB of disk; compare the last column with |u_K| from uk.c)
import sys, numpy as np
a = np.fromfile(sys.argv[1], dtype=np.uint64).reshape(-1, 2); lo, hi = a[:, 0], a[:, 1]
LT = len(lo).bit_length() - 1
m = {}
for k in range(1, 40):  # m(k): first return of the low k bits to 0 is at tick 2^m(k)
    z = np.nonzero((lo & np.uint64((1 << k) - 1)) == 0)[0]
    if len(z) < 2: break
    t = int(z[1]); assert t & (t - 1) == 0; m[k] = t.bit_length() - 1
for l in range(0, LT - 7):
    K = max([k for k in m if m[k] <= l] + [0])   # bits fixed by N mod 2^l
    M = 256
    idx = np.arange(1 << l)[:, None] + (np.arange(M)[None, :] << l)
    L, H = lo[idx], hi[idx]
    w = (L >> np.uint64(K)) | (H << np.uint64(64 - K)) if 0 < K < 64 else (L if K == 0 else H >> np.uint64(K - 64))
    classes = set()
    for row in w:  # residual function N' -> bits K..K+63 of h(r + 2^l N'), with its common low prefix stripped
        d = int(np.bitwise_or.reduce(row ^ row[0]))
        classes.add(b'c' if d == 0 else (row >> np.uint64((d & -d).bit_length() - 1)).tobytes())
    print(f"l={l:2d} K={K:2d} residues={1 << l:7d} classes>={len(classes)}", flush=True)
