import re, sys, collections
def parse(line):
    f = line.split(); return int(f[0]), f[1], int(f[2]), int(f[3]), int(f[4]), f[5]
def split(cells):
    """leading zeros, then [(token, sep)], token = maximal word without 00 (dot notation), sep = number of 0s after it"""
    s = cells.lstrip('0'); lead = len(cells) - len(s)
    out = []
    for m in re.finditer(r'(1(?:0?1)*)(0*)', s):
        w = m.group(1); out.append(('.'.join(str(len(r)) for r in w.split('0')), len(m.group(2))))
    return lead, out
if __name__ == '__main__':
    c = collections.Counter(); seps = collections.Counter()
    for line in open(sys.argv[1]):
        st, S, h, lo, hi, cells = parse(line); lead, toks = split(cells)
        for t, z in toks: c[t] += 1; seps[z] += 1
    print(len(c), seps.most_common())
    for t, n in c.most_common(40): print(n, t)
