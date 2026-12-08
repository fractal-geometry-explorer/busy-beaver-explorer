"""Item 31 near-miss analysis: compare the deficit histograms of summary.json with a random model.
Random model: the number at an event is a uniform L-bit number.
- m0/m1 (lone block x; deficit = bitlen(odd part of x+3) - 2, 1 when the odd part is 1): P(d=0) = 2^(1-L) (odd part 3),
  P(d=1) = 3*2^(1-L) (odd part 1, 5 or 7), P(d) = 2^(d+1-L) for d >= 2.
- m2 (last block b at a right-end pass; deficit = bitlen(b) - trailing ones): P(d=0) = 2^(1-L) (all ones),
  P(d=1) = 0, P(d) = 2^(d-1-L) for d >= 2.
Only events with L >= 16 are compared (smaller numbers occur only in the fixed start of the run).
usage: python3 analyse.py summary.json"""
import json, sys

def pdef(G, L, d):
    if d == 0: return 2.0 ** (1 - L)
    if G: return 0.0 if d == 1 else 2.0 ** (d - 1 - L)
    return 3 * 2.0 ** (1 - L) if d == 1 else 2.0 ** (d + 1 - L)

S = json.load(open(sys.argv[1]))
for m, v in S.items():
    G = m.startswith('1RB1RA')
    ev = [h for h in v['hist'] if h[0] >= 16]
    obs = {}
    for L, d, c in ev: obs[d] = obs.get(d, 0) + c
    per = {}
    for L, d, c in v['hist']: per[L] = per.get(L, 0) + c * pdef(G, L, 0)
    print(m, 'applications %.3g' % v['applications'], 'events', v['events'], 'closest', v['closest'])
    print('  events with >= 16 bits: %d; expected halts among them (random model): %.2f'
          % (sum(c for L, d, c in ev), sum(c * pdef(G, L, 0) for L, d, c in ev)))
    print('  deficit: observed vs expected', [(dd, obs.get(dd, 0), round(sum(c * pdef(G, L, dd) for L, d, c in ev), 2)) for dd in range(1, 8)])
    print('  expected halts per bit length (last 10):', ' '.join('%d:%.4f' % (L, per[L]) for L in sorted(per)[-10:]))
