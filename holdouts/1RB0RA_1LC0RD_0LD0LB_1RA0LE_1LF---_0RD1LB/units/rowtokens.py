"""The left-end visits listed by snap.c (from step 10^6 on) as rows of groups, for neighbours.py and neighbourmc.cpp.
A line: ^ab (left edge: length mod 4 and first cell of the first alternating stretch; ^cells followed by "near" if it is short),
then groups (cells) and ~n (CUT or more alternating cells between two groups, both inner edge cells counted, length mod 4), then
$cells (the right end).  usage: python3 rowtokens.py snap.txt rows.txt [CUT]"""
import sys
def tokens(a, cut):
    k = 0 if a[0][0] in 'IO' else int(a[0]); items = a[1:] if k else a; b = items[0][0] == 'I'; first = (b + k) % 2; cur = ''
    out = ['^%d%d' % ((k + 1) % 4, first) if k + 1 >= cut else '^' + ''.join(str((first + i) % 2) for i in range(k + 1)) + 'near']
    for x in items:
        if x[0] in 'IO': cur += str(int(x[0] == 'I')) * int(x[1:])
        elif int(x) + 2 >= cut: out += [cur, '~%d' % ((int(x) + 2) % 4)]; cur = ''
        else: cur += ''.join(str((int(cur[-1]) + 1 + i) % 2) for i in range(int(x)))
    return out + ['$' + cur.rstrip('0') + '0']
if __name__ == '__main__':
    rows = {}; cut = int(sys.argv[3]) if len(sys.argv) > 3 else 28
    for l in open(sys.argv[1]):
        a = l.split()
        if len(a) > 2 and a[0].isdigit() and int(a[0]) >= 10**6: rows[' '.join(tokens(a[1:], cut))] = 1
    open(sys.argv[2], 'w').write('\n'.join(rows) + '\n')
