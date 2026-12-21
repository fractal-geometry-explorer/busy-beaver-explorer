"""Check the jump list of busycoq PR 136 two independent ways:
 (1) brute-force iteration of stepA for the short jumps (exact endpoint and bounce count);
 (2) for every jump, the bounce count mod 8 from the displacement alone: every increment of stepA is 6 mod 16,
     so 6*count = x' - x0 (mod 16), i.e. count = 3^-1 * (x'-x0)/2 (mod 8).
"""
import re, sys
src = open(sys.argv[1] if len(sys.argv) > 1 else __file__.rsplit('/', 1)[0] + '/pr136.v').read()
blk = src[src.index('Definition jsAll'):src.index('Lemma checkPartA_jsAll')]
J = [tuple(int(v, 0) for v in t) for t in re.findall(r'\((\w+)%N, (\w+)%N, (\w+)%N, (\w+)%N, (\w+)%N, (\w+)%N\)', blk)]
print(len(J), 'jumps')
def ctz_f(f, n):
    c = 0
    while c < f and n % 2 == 0: n //= 2; c += 1
    return c
def cto_f(f, n):
    c = 0
    while c < f and n % 2 == 1: n //= 2; c += 1
    return c
def stepA(L, x):
    P = 1 << L
    if x % 2 == 0: return None
    if x % 4 == 3: return x + 6 if x + 6 < P else None
    if x % 8 == 5: return x + 22 if (5 <= L and x + 22 < P) else None
    if x % 16 == 1:
        if x // 8 == 0: return None
        a = ctz_f(L, x // 8); nx = x + 2 ** (a + 5) + 38
        return nx if nx < P else None
    if (x // 16) % 2 == 0:
        r = cto_f(L, x // 32); nx = x + 2 ** (r + 7) + 102
        return nx if (5 + r < L and nx < P) else None
    if x // 32 == 0: return None
    m = ctz_f(L, x // 32)
    if L <= 5 + m: return None
    if (x // 2 ** (6 + m)) % 2 == 1:
        nx = x + 2 ** (m + 9) - 26
    else:
        r = cto_f(L, x // 2 ** (7 + m)); nx = x + 2 ** (m + r + 9) + 2 ** (m + 8) - 26
    return nx if nx < P else None
inv3 = pow(3, -1, 8)
ok1 = ok2 = 0
for (L, x0, M, x1, b, k0) in J:
    # (2) displacement congruence
    c8 = ((x1 - x0) // 2 * inv3) % 8
    mm = min(M, 3)
    good2 = (c8 - b) % (1 << mm) == 0
    ok2 += good2
    s = f"len={L:3d} M={M:3d} count={b:#x} disp-count-mod8={c8}  {'OK' if good2 else 'MISMATCH'}"
    if L <= 29:
        x, n = x0, 0
        while True:
            y = stepA(L, x)
            if y is None: break
            x, n = y, n + 1
        good1 = (x == x1 and (n - b) % (1 << M) == 0)
        ok1 += good1
        s += f"  brute: end={'=' if x == x1 else '!='} count={n:#x} {'OK' if good1 else 'MISMATCH'}"
    print(s)
print('displacement check', ok2, '/', len(J), '; brute-force', ok1, 'short jumps OK')
