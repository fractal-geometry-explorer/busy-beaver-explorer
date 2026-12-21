import sys, collections
TM = "1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA"
T = {}
for i, part in enumerate(TM.split('_')):
    for r in (0, 1):
        t = part[3*r:3*r+3]
        T[(i, r)] = None if t == '---' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
N = int(sys.argv[1])
tape = bytearray(1 << 22); pos = 1 << 21; st = 0; hi = pos
Y = collections.Counter(); z4 = 0
for s in range(N):
    r = tape[pos]; t = T[(st, r)]
    if t is None: print('HALT', s); break
    tape[pos] = t[0]; pos += t[1]; st = t[2]
    if pos > hi: hi = pos
    if st == 1 and tape[pos] == 0 and tape[pos+1] == 0 and tape[pos+2] == 1 and tape[pos-1] == 1 and tape[pos-2] == 1:
        y = bytes(tape[pos+3:min(pos+15, hi+2)]).translate(bytes.maketrans(b'\x00\x01', b'01')).decode()
        Y[y[:10]] += 1
print('steps', s)
for y, n in Y.most_common(60): print(n, y)
print('with 00010 prefix', sum(n for y, n in Y.items() if y.startswith('00010')))
