import sys, collections, re
TM = "1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA"
T = {}
for i, part in enumerate(TM.split('_')):
    for r in (0, 1):
        t = part[3*r:3*r+3]
        T[(i, r)] = None if t == '---' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
N = int(sys.argv[1])
tape = bytearray(1 << 22); pos = 1 << 21; st = 0; hi = pos
Z = collections.Counter(); C4 = collections.Counter(); n11 = 0; k = 0
tbl = bytes.maketrans(b'\x00\x01', b'01')
for s in range(N):
    r = tape[pos]; t = T[(st, r)]
    if t is None: print('HALT', s); break
    tape[pos] = t[0]; pos += t[1]; st = t[2]
    if pos > hi: hi = pos
    if st == 1 and tape[pos] == 0 and tape[pos+1] == 0 and tape[pos+2] == 1 and tape[pos-1] == 1 and tape[pos-2] == 1:
        k += 1
        if k % 7: continue
        y = bytes(tape[pos+3:hi+1]).translate(tbl).decode().rstrip('0')
        if '11' in y: n11 += 1
        runs = [len(m) for m in re.findall('0+', y)]
        Z[max(runs, default=0)] += 1
        for m in re.finditer('(?=(.{0,8})0000)', y): C4[m.group(1)] += 1
print('steps', s, 'moments', k, 'Y with 11', n11, 'max zero run', dict(Z))
for c, n in C4.most_common(15): print(n, repr(c))
