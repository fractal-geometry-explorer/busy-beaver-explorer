def parse(m):
    T = m.split('_'); return [[T[q][3*r:3*r+3] for r in range(2)] for q in range(len(T))]
def tnf(m, N=20000):
    t = parse(m); n = len(t)
    order = [0]; tape = {}; h = 0; q = 0
    for _ in range(N):
        tr = t[q][tape.get(h, 0)]
        if tr[2] == '-' : break
        tape[h] = int(tr[0]); h += 1 if tr[1] == 'R' else -1; q = ord(tr[2]) - 65
        if q not in order: order.append(q)
        if len(order) == n: break
    order += [x for x in range(n) if x not in order]
    ren = {o: i for i, o in enumerate(order)}
    mir = t[0][0][1] == 'L'
    out = []
    for o in order:
        row = ''
        for r in range(2):
            tr = t[o][r]
            if tr[2] == '-': row += '---'; continue
            d = tr[1]
            if mir: d = 'L' if d == 'R' else 'R'
            row += tr[0] + d + chr(65 + ren[ord(tr[2]) - 65])
        out.append(row)
    return '_'.join(out)
