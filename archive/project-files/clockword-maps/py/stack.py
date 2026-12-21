"""Check the stack formula of a failed tick against the hybrid run (clock at the left end).

stack(j, 0) = A 0^(s + g j - pz)       (then the P-step region 0^pz Bp Z> PR W)
stack(j, R) = A 0^(s - pz + g (j - i - 1)) ++ stack(i, R - 2^i),  i = floor(log2 R)   (R >= 1)
written left to right.  Phase from PS = 0^inf Y> J(j0, W) ... ticks j0, j0+1, ... (2^j P-steps each).
"""
import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/holdouts/R02-clock-word/py")
import clockx, clock

def stack(sp, g, j, R):
    A, s, Bp, PR, pz = sp
    if R == 0:
        return list(A) + [0] * (s + g * j - pz)
    i = R.bit_length() - 1
    return list(A) + [0] * (s - pz + g * (j - i - 1)) + stack(sp, g, i, R - 2 ** i)

def first_abn(c, W, kstart):
    """Number M of normal P-steps from W before the first abnormal one, ticks kstart, kstart+1, ...
    Returns (K, R, W_K_R, M)."""
    k = kstart; M = 0
    while True:
        r = c.Q(k, W)
        if r[0] == "abn":
            break
        pre, rr, cost = r
        W = (pre + W[rr:]).rstrip(b"\0") if len(pre) else W[rr:]
        W = bytes(W)
        M += 2 ** k; k += 1
    K = k; R = 0
    # inside tick K: binary descent over sub-blocks of 2^i (first P-step, then subticks 0..K-1)
    # sequence of P-steps of tick K: 1 (the first), then 2^0, 2^1, ..., 2^(K-1)
    r = c.Q(0, W)
    if r[0] == "abn":
        return K, 0, W, M
    pre, rr, _ = r; W = bytes((pre + W[rr:]).rstrip(b"\0")); R = 1
    for i in range(K):
        r = c.Q(i, W)
        if r[0] == "abn":
            # descend into subtick i: its first P-step then subticks 0..i-1
            return descend(c, W, i, K, R, M)
        pre, rr, _ = r; W = bytes((pre + W[rr:]).rstrip(b"\0")); R += 2 ** i
    raise RuntimeError("tick K completed?")

def descend(c, W, i, K, R, M):
    r = c.Q(0, W)
    if r[0] == "abn":
        return K, R, W, M + R
    pre, rr, _ = r; W = bytes((pre + W[rr:]).rstrip(b"\0")); R += 1
    for i2 in range(i):
        r = c.Q(i2, W)
        if r[0] == "abn":
            return descend(c, W, i2, K, R, M)
        pre, rr, _ = r; W = bytes((pre + W[rr:]).rstrip(b"\0")); R += 2 ** i2
    raise RuntimeError("subtick completed?")
