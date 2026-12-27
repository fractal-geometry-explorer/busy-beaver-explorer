"""Do the one-shot units 111 and 000 ever stand alone in the real run?  Looks at the tape after every EVERY-th meeting, any
head position, and prints for 111 and 000 the smaller and the larger of the two gaps beside them.
usage: python3 oneshot.py STEPS EVERY [state.pkl of longjob.py]"""
import sys, os, collections, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macro2
S = pickle.load(open(sys.argv[3], 'rb'))[0] if len(sys.argv) > 3 else macro2.Sim2(10)
lim = float(sys.argv[1]) + (S.steps if len(sys.argv) > 3 else 0); ev = int(sys.argv[2])
ONE = (bytes([1, 1, 1]), bytes([0, 0, 0])); n = looks = seen = alone = clusters = 0; near = collections.Counter()
while S.steps < lim:
    S.meet(); n += 1
    if n % ev: continue
    looks += 1; clusters += len(S.cl) - 2
    for i in range(1, len(S.cl) - 1):
        if S.cl[i] in ONE:
            seen += 1; a = min(S.gap[i - 1], S.gap[i]); near[a] += 1; alone += a > 25
print('to step %.4g: %d looks at the tape, %d clusters, %d of them 111 or 000, %d alone (both gaps over 25)' % (S.steps, looks, clusters, seen, alone))
print('smaller gap beside them, most common:', near.most_common(8), 'largest', max(near) if near else None)
