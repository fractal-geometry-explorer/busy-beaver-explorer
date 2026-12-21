import sys, collections
TM = "1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA"
T = {}
for i, part in enumerate(TM.split('_')):
    for r in (0, 1):
        t = part[3*r:3*r+3]
        T[(i, r)] = None if t == '---' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
N = int(sys.argv[1])
tape = bytearray(1 << 23); pos = 1 << 22; st = 0; hi = pos; lo = pos
tbl = bytes.maketrans(b'\x00\x01', b'01')
pend = None; AFT = []; last = None; OV = collections.Counter(); nov = 0
for s in range(N):
    r = tape[pos]; t = T[(st, r)]
    if t is None: print('HALT', s); break
    tape[pos] = t[0]; pos += t[1]; st = t[2]
    if pos > hi: hi = pos
    if pos < lo:
        lo = pos; nov += 1
        if last is not None: OV[last] += 1
        pend = last; last = None
    if st == 1 and tape[pos] == 0 and tape[pos+1] == 0 and tape[pos+2] == 1 and (pend is not None or (tape[pos-1] == 1 and tape[pos-2] == 1)):
        last = bytes(tape[pos+3:min(pos+17, hi+1)]).translate(tbl).decode()
        if pend is not None:
            AFT.append((pend, bytes(tape[lo:pos]).translate(tbl).decode()[-40:], bytes(tape[pos+3:min(pos+60, hi+1)]).translate(tbl).decode())); pend = None
print('steps', s, 'new-left events', nov)
for y, n in OV.most_common(40): print(n, y)
for a, l, b in AFT: print(a, '| left', l, '| Y', b, b.find(a))
