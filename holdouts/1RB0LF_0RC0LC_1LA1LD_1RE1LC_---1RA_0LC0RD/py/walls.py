"""Segment a record tape (head in B at the right end) into runs of 0101111 cut at full aligned blocks and walls."""
import sys
WORD = "0101111"
def segment(s, x0):
    """s: tape string, x0: absolute position of s[0]. returns list of items: ('run', start_abs, nblocks) / ('lit', str)."""
    n = len(s); i = 0; out = []
    while i < n:
        # find a full aligned block start at j>=i such that blocks repeat >=2
        j = s.find(WORD, i)
        if j < 0: out.append(('lit', s[i:])); break
        k = j
        while s.startswith(WORD, k): k += 7
        nb = (k - j) // 7
        if nb >= 2:
            if j > i: out.append(('lit', s[i:j]))
            out.append(('run', j + x0, nb)); i = k
        else:
            out.append(('lit', s[i:j+1])); i = j + 1
    # merge consecutive lits
    res = []
    for it in out:
        if res and it[0] == 'lit' and res[-1][0] == 'lit': res[-1] = ('lit', res[-1][1] + it[1])
        else: res.append(it)
    return res
if __name__ == '__main__':
    for line in open(sys.argv[1]):
        t, lo, s = line.split()
        segs = segment(s, int(lo))
        print(t, ' '.join(f"{it[2]}" if it[0]=='run' else f"<{it[1]}>" for it in segs))
