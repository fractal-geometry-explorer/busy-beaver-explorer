"""agg.py DIR...: sum ncal outputs; observed vs the uniform model (1/4 sum 1/N per value of d, y and Y together)."""
import sys, glob
DW, NB = 16, 31
def agg(dirs):
    S = P = 0; ex = [0] * 33; bins = {'+': [0] * NB, '-': [0] * NB}; n = 0
    for d in dirs:
        for f in glob.glob(d + '/*.txt'):
            L = open(f).read().split('\n'); h = L[0].split()
            P += int(h[3]); S += float(h[7]); n += 1
            for l in L[1:]:
                if l.startswith('ex '):
                    for i, x in enumerate(l.split(':')[1].split()): ex[i] += int(x)
                elif l.startswith('bin '):
                    sg = l.split()[2][0]
                    for i, x in enumerate(l.split(':')[1].split()): bins[sg][i] += int(x)
    return n, P, S, ex, bins
if __name__ == '__main__':
    n, P, S, ex, bins = agg(sys.argv[1:])
    e = 0.25 * S
    print(f'{n} segments, {P} passes, sum 1/N {S:.4f}, expected per d value {e:.4f}')
    for W in (0, 3, 8, 16):
        o = sum(ex[16 - W:17 + W]); print(f'|d|<={W}: {o} vs {(2*W+1)*e:.2f}  ratio {o/((2*W+1)*e):.3f}')
    print('d<0 (-16..-1):', sum(ex[:16]), ' d>0 (1..16):', sum(ex[17:]), f' expected each {16*e:.2f}')
    print('d by value:', ' '.join(f'{d:+d}:{ex[d+16]}' for d in range(-16, 17)))
    for k in range(4, NB):
        w = 2 ** k
        if bins['+'][k] + bins['-'][k] == 0 and w * e < 0.5: continue
        print(f'|d| in [2^{k},2^{k+1}): + {bins["+"][k]} - {bins["-"][k]} expected each {w*e:.1f}  ratio + {bins["+"][k]/(w*e):.3f} - {bins["-"][k]/(w*e):.3f}')
