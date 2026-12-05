"""Merge the 10^9-step signatures (recseq.c output) with deep ones (recsig.py / recsigc.cpp output).

Deep events are kept only once both extents exceed 2K + 1 (the first block window is not exact), and a deep line
replaces the 10^9 one when it holds more events; of several deep lines for a machine the longest is used.
usage: python3 merge_deep.py REC_1E9 DEEP... > merged.txt"""
import re
import sys

base = {l.split()[0]: l.rstrip('\n') for l in open(sys.argv[1]) if l.strip()}
deep = {}
for f in sys.argv[2:]:
    for l in open(f):
        if '| ERROR' in l or ' | ' not in l:
            continue
        m = l.split()[0]
        K = int(re.search(r'K=(\d+)', l).group(1))
        ev = [e for e in l.split(' | ')[0].split()[1:] if min(int(e.split(':')[1]), int(e.split(':')[2])) > 2 * K + 1]
        if m not in deep or len(ev) > len(deep[m][0]):
            deep[m] = (ev, l.split(' | ')[1].strip())
n = 0
for m, l in base.items():
    if m in deep and len(deep[m][0]) > len(l.split(' | ')[0].split()) - 1:
        print('%s %s | %s' % (m, ' '.join(deep[m][0]), deep[m][1]))
        n += 1
    else:
        print(l)
print('replaced %d of %d' % (n, len(deep)), file=sys.stderr)
