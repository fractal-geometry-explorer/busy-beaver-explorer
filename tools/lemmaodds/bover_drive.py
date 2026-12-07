# drive.py: lemma odds for "every B-overflow transient recovers" (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC).
# At the end of E-mode (the E->A change), overwrite the block's low digits with random base-3 digits (length
# w//2 + 4), the four t digits and G' with random values, and run seam.c until the first steady visit.
# Outcome: steady (recovered), HALT, or none (no steady visit within MAXSTEPS: a violation or a stall).
import subprocess, random, sys, collections
W = [int(x) for x in sys.argv[1].split(',')]; MS = sys.argv[2].split(','); TR = int(sys.argv[3]); random.seed(int(sys.argv[4]))
for w in W:
    for ms in MS:
        m = eval(ms.replace('w', str(w)))
        c = collections.Counter(); bad = []
        for t in range(TR):
            dig = ''.join(random.choice('012') for _ in range(w // 2 + 4))
            td = ''.join(random.choice('012') for _ in range(4)); g = random.choice('012')
            out = subprocess.run(['./seam', str(w), str(random.randint(0, 1)), str(random.randint(0, 20)), str(m), '2000000000', '7', dig, td, g],
                                 capture_output=True, text=True).stdout.strip().split('\n')
            last = out[-1]
            k = 'steady' if last.startswith('steady') else 'HALT' if last.startswith('HALT') else 'none'
            c[k] += 1
            if k != 'steady': bad.append((dig, td, g, last[:80]))
            elif 'finalbounces=' in last: c['fb_max'] = max(c['fb_max'], int(last.split('finalbounces=')[1].split()[0]))
        print('w=%d m=%d trials=%d %s' % (w, m, TR, dict(c)))
        for b in bad[:5]: print('   ', b)
        sys.stdout.flush()
