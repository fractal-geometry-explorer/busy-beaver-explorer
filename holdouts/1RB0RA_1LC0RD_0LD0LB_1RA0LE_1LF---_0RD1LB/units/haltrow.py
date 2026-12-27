"""A tape with units far apart that halts: left edge, 54 units 111, three units, a right end of the real run, blank.
A unit 111 met from the right vanishes and sends the head back to the right once, in a phase fixed by its position mod 4.
So 54 of them, at the right distances, make a rhythm of 53 letters, and this one makes the three units halt.
Plain simulation, nothing assumed.   usage: python3 haltrow.py [GAP]"""
import sys
RHYTHM = '20200022000220002200022002220220002200022000220000222'
THREE = '0001001010101010101010101010101010101010101010101101010101010101010101010101010101010101000100'
END = '1'
G = int(sys.argv[1]) if len(sys.argv) > 1 else 300
def stretch(t, n):
    for _ in range(n): t.append(1 - t[-1])
def tape():
    phase = [0]
    for d in RHYTHM: phase.append((phase[-1] + int(d)) % 4)
    t = [1]
    for f in reversed(phase):                 # the rightmost unit answers first
        g = G
        while (len(t) + g) % 4 != -f % 4: g += 1
        if (t[-1] + g) % 2 == 1: raise ValueError   # the last cell of the gap must be 0
        stretch(t, g); t += [1, 1, 1]
    n = len(t); g = G + 2
    if (t[-1] + g) % 2 == 0: g += 1
    stretch(t, g); t += map(int, THREE)
    g = 10 * G + 1; stretch(t, g if (t[-1] + g) % 2 == int(END[0]) else g + 1)
    q = len(t) - 1; return t + list(map(int, END)), q
RULE = {'A': ((1, 1, 'B'), (0, 1, 'A')), 'B': ((1, -1, 'C'), (0, 1, 'D')), 'C': ((0, -1, 'D'), (0, -1, 'B')),
        'D': ((1, 1, 'A'), (0, -1, 'E')), 'E': ((1, -1, 'F'), None), 'F': ((0, 1, 'D'), (1, -1, 'B'))}
if __name__ == '__main__':
    t, q = tape(); print('%d cells, head at %d just left of the right end' % (len(t), q))
    t = [0] * 50000 + t + [0] * 50000; q += 50000; s = 'C' if t[q] else 'B'
    for n in range(2 * 10**7):
        r = RULE[s][t[q]]
        if r is None: print('HALT after %d steps, reading 1 in state E; left of it %s' % (n, ''.join(map(str, t[q - 12:q + 13])))); break
        t[q] = r[0]; q += r[1]; s = r[2]
    else: print('no halt')
