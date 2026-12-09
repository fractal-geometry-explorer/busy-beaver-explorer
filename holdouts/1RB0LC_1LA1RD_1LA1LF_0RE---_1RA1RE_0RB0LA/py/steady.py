"""steady.py : check the steady regime against direct simulation.

Runs the machine from blank tape (plain Python, about 3 s) and finds every start of a sweep to the right at which the
tape is  GL A> t_2^3 t_5^a M t_5^b t_2  (t_k = (01)^k 0, GL = 10111110111110101010101010111011, blank beyond).
For each it prints the step, a, M, b and whether step, a and b agree with the macro rule
X(a+1, M, b) -> X(a, M, b+3) in 1389 + 144 (a + b) + 3 (rcost M + lcost M) steps (lean/Steady.lean, steady_cycle),
where rcost sums 32j+5 and lcost 6j+5 over the tokens t_(3j+2) of M.

Also: python3 steady.py tokens STEPS EVERY  prints the tape as a token list at every EVERY-th new leftmost cell.
"""
import sys

MACHINE = "1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA"
T = {}
for i, g in enumerate(MACHINE.split('_')):
    for b in range(2):
        x = g[3 * b:3 * b + 3]
        T[(i, b)] = None if x[2] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
GL = [int(c) for c in '10111110111110101010101010111011']


def toks(tape, i):
    """standard tokens (01)^k 0 from cell i; returns (list of k, end index)"""
    out = []
    while True:
        k, j = 0, i
        while j + 1 < len(tape) and tape[j] == 0 and tape[j + 1] == 1:
            k += 1; j += 2
        if k == 0 or j >= len(tape) or tape[j] != 0:
            return out, i
        out.append(k); i = j + 1


def rle(ks):
    out, i = [], 0
    while i < len(ks):
        j = i
        while j < len(ks) and ks[j] == ks[i]: j += 1
        out.append(str(ks[i]) if j - i == 1 else '%s^%d' % (ks[i], j - i)); i = j
    return ' '.join(out)


def steady(maxsteps=230000):
    N = 4000
    tape = [0] * N; h = N // 2; s = 0; n = 0
    pred = None
    agree = total = 0
    while n < maxsteps:
        tr = T[(s, tape[h])]
        if tr is None:
            print('HALT', n); return
        w, d, s = tr; tape[h] = w; h += d; n += 1
        if s == 0 and tape[h - 3:h] == [0, 1, 1]:
            # left part must be blank + GL
            lo = h - len(GL)
            if tape[lo:h] != GL or any(tape[lo - 40:lo]):
                continue
            ks, e = toks(tape, h)
            if any(tape[e:e + 40]) or len(ks) < 4 or ks[:3] != [2, 2, 2] or ks[-1] != 2:
                continue
            body = ks[3:-1]; a = 0
            while a < len(body) and body[a] == 5: a += 1
            b = 0
            while b < len(body) - a and body[len(body) - 1 - b] == 5: b += 1
            M = body[a:len(body) - b]
            ok = pred is None or pred == (n, a, M, b)
            total += 1; agree += ok
            print(n, 'a=%d' % a, 'M=[%s]' % rle(M), 'b=%d' % b, 'agrees with the rule' if ok else 'DIFFERS')
            if a >= 1:
                js = [(k - 2) // 3 for k in M]
                cost = 1389 + 144 * (a - 1 + b) + 3 * sum(32 * j + 5 + 6 * j + 5 for j in js)
                pred = (n + cost, a - 1, M, b + 3)
            else:
                pred = None
    print('%d steady configurations, %d agree with the predicted step and counts' % (total, agree))


def tokens(maxsteps, every):
    N = 1 << 17
    tape = [0] * N; h = N // 2; s = 0; lo = hi = h; v = 0
    for n in range(1, maxsteps + 1):
        tr = T[(s, tape[h])]
        if tr is None:
            print('HALT', n); return
        w, d, s = tr; tape[h] = w; h += d
        hi = max(hi, h)
        if h < lo:
            lo = h; v += 1
            if v % every == 0:
                i, out = lo, []
                while i <= hi:
                    j = i
                    while j < hi and not (tape[j] == 0 and tape[j + 1] == 0): j += 1
                    p = tape[i:j + 1]
                    if len(p) % 2 == 1 and all(p[q] == q % 2 for q in range(len(p))):
                        out.append(len(p) // 2)
                    else:
                        out.append('[' + ''.join(map(str, p)) + ']')
                    i = j + 1
                print(n, 'ABCDEF'[s] + '>', rle(out))


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'tokens':
        tokens(int(float(sys.argv[2])), int(sys.argv[3]))
    else:
        steady()
