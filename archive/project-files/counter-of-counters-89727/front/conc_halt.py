import sys
TM = "1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA"
T = {}
for i, part in enumerate(TM.split('_')):
    for r in (0, 1):
        t = part[3*r:3*r+3]
        T[(i, r)] = None if t == '---' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
gs = eval(sys.argv[1])
cells = ''.join('01' * p + '11' * q for p, q in reversed(gs)) + '001'
tape = bytearray(1 << 20); base = 1 << 19
for i, c in enumerate(cells): tape[base + i] = int(c)
pos = base + len(cells) - 3; st = 1
for s in range(int(sys.argv[2])):
    t = T[(st, tape[pos])]
    if t is None: print('HALT after', s, 'steps'); break
    tape[pos] = t[0]; pos += t[1]; st = t[2]
else: print('no halt in', s + 1)
