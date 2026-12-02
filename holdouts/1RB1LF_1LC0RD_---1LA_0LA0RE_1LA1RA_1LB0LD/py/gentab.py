import sys, time
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import zonemap as Z
lim = int(sys.argv[1])
idx = {(): 0}; order = [()]; rows = []
i = 0; t0 = time.time()
while i < len(order) and len(order) < lim:
    tl = order[i]; row = []
    for c in range(3):
        r = Z.tail_map(tl, c + 1)
        if r[0] == 'halt': row.append(('H',))
        elif r[0] == 'stuck': row.append(('S',))
        else:
            N, T2 = r
            if T2 not in idx: idx[T2] = len(order); order.append(T2)
            row.append((N - 8, idx[T2]))
    rows.append(row); i += 1
with open('tab.txt', 'w') as f:
    f.write(f"{len(rows)}\n")
    for j, row in enumerate(rows):
        f.write(' '.join('H' if r[0]=='H' else 'S' if r[0]=='S' else f"{r[0]},{r[1]}" for r in row))
        f.write(f"  # {''.join(map(str,order[j]))}\n")
print(len(rows), 'rows', len(order), 'tails', 'maxlen', max(len(t) for t in order[:len(rows)]), '%.1fs' % (time.time()-t0))
print(sum(r[0]=='H' for row in rows for r in row), 'halting entries')
