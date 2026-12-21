import sys, random, collections
sys.path.insert(0, '/home/user/work/port')
import vis14
def enc(bits_top_first): return ''.join('100' if c == '1' else '000' for c in bits_top_first)
def census(T, Lb, b, seed=7):
    random.seed(seed)
    seqs = collections.Counter(); ex = {}
    for t in range(T):
        N = (1 << Lb) | random.getrandbits(Lb)
        top = bin(N)[2:]
        E = enc(top)
        tr = vis14.trace(N, N.bit_length() + 2, 1, b)
        seq = []
        for x in tr:
            if x[0] == 'phase': continue
            if x[0] in ('END', 'HALT'): seq.append(x[0]); break
            L = x[1]
            # untouched whole words from the top
            w = 0
            while 3 * (w + 1) <= len(L) and L[3*w:3*w+3] == E[3*w:3*w+3]: w += 1
            w = max(0, w - 0)
            consumed = top[w:][::-1]            # low digits not in the untouched prefix, lowest first
            tail = L[3*w:]
            seq.append((x[0], len(consumed), tail if len(tail) <= 14 else tail[:6] + '..' + tail[-6:]))
        key = tuple(seq)
        seqs[key] += 1; ex.setdefault(key, N)
    return seqs, ex
if __name__ == '__main__':
    b = int(sys.argv[2])
    seqs, ex = census(int(sys.argv[1]), 20, b)
    for k, v in sorted(seqs.items(), key=lambda kv: -kv[1])[:int(sys.argv[3])]:
        print(v, bin(ex[k])[-10:], k)
