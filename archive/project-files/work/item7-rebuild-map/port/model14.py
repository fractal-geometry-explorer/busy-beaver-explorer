"""The reading automaton of 14216 (crossings tabulated by xb2.py), checked against closed.py's map."""
import sys, random; sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/py')
import closed
def val(bits): return sum(1 << i for i, b in enumerate(bits) if b)
S = {'00': [0, 1, 0], '10': [0, 0, 0]}
def pre_b(i, f, V):
    """E-b: V' for width 2i"""
    if i >= 1: return [0] + [1] * (3 * i - 1) + S[f] + V
    if f == '00': return [1, 0, 0] + V
    # f == 10: 111 ++ dec V
    W = list(V); k = 0
    while not W[k]: W[k] = 1; k += 1
    W[k] = 0
    return [1, 1, 1] + W
def run(a, b, n, N, trace=None):
    T = [(N >> i) & 1 for i in range(N.bit_length())]   # low first
    V = [1] * n
    if a == 0:
        X = N + 1; V = [1] * (n + 1)
        return (1, b, len(V), X + val(V))
    if b == 1:
        st = ('Z', '00', []); 
    else:
        k = 0
        while T[k]: k += 1
        T = T[k + 1:]; st = ('K', '00', [0] * (k + 1))
    def jc(T):
        """T = 1^j 0 0^z 1 T2 -> (A', T2)"""
        j = 0
        while T[j]: j += 1
        assert T[j] == 0
        z = 0
        while T[j + 1 + z] == 0: z += 1
        return [0] * j + [1] + [0] * z, T[j + 2 + z:]
    while True:
        if trace: trace(st, len(T), val(V), len(V))
        kind, f, A = st
        w = len(A)
        if w:
            k = (1 << w) - 1 - val(A)
            Vv = val(V) - k; assert Vv >= 0
            V = [(Vv >> i) & 1 for i in range(len(V))]; A = [1] * w
        i = w // 2
        if w % 2 == 1:
            x = T[0]; A2, T2 = jc(T[1:])
            V = [x] + [1] * (3 * i) + S[f] + V
            fl = (0, x); break
        if T[0] == 0 and T[1] == 1:
            V = [1] * (3 * i) + S[f] + V; T = T[2:]; st = ('Z', '10', []); continue
        if T[0] == 0 and T[1] == 0:
            z = 0
            while T[2 + z] == 0: z += 1
            V = pre_b(i, f, V); T = T[3 + z:]; st = ('K', '10', [1] + [0] * z); continue
        y = T[1]; A2, T2 = jc(T[2:])
        V = [0] + [1] * (3 * i) + S[f] + V
        fl = (1, 1 - y); break
    X = val(A2 + [1] + T2)
    return (fl[0], fl[1], len(V), X + val(V))
if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[2])); B = int(sys.argv[3]); bad = 0; tot = 0
    for t in range(int(sys.argv[1])):
        a = rnd.randint(0, 1); b = rnd.randint(0, 1)
        N = (1 << B) | rnd.getrandbits(B); n = B + rnd.randint(1, 3)
        exp = closed.step(a, b, n, N)
        if exp is None: continue
        try: got = run(a, b, n, N)
        except (IndexError, AssertionError) as e: got = ('ERR', str(e))
        tot += 1
        if got != exp:
            bad += 1
            if bad < 10: print('differs', a, b, n, bin(N), exp, got)
    print(tot, 'checked,', bad, 'differ')
