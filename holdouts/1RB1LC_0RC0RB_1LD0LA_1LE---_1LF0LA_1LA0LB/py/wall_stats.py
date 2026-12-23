"""The stretch of lone ones above the highest block, along the orbit of the closed map (see WALL.md).

For each rebuild of the orbit from s4 (n = 287, the state `lean/Orbit.lean` reaches from blank tape) the counter N is
read from the top down: after the top sentinel, the lone ones (runs of one 1) separated by gaps of at least 3 zeros,
until the first block (a run of two or more ones) or a gap shorter than 3 (the dense low part).  Prints the fewest
lone ones of each parity of position seen there, and how many walks read past the highest block or dense part.

usage: python3 wall_stats.py T          T rebuilds (6000: about 20 s)
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import map as m


def stretch(N):
    """(lone ones above the highest obstacle by parity of position [even, odd], height of that obstacle)"""
    s = bin(N)[2:]; pos = len(s); lone = [0, 0]; first = True
    for mm in re.finditer(r'0+|1+', s):
        c, l = mm.group(0)[0], len(mm.group(0))
        if c == '1':
            if first and l == 1: first = False; pos -= l; continue
            first = False
            if l >= 2: break
            lone[(pos - 1) % 2] += 1
        elif l < 3: break
        pos -= l
    return lone, pos


def main():
    T = int(sys.argv[1])
    h, n, N = 0, 287, 248661618204893321077690972086333608119587273855594536335183668357963561277107308855295
    mins = [10 ** 9, 10 ** 9]; past = []
    for k in range(T):
        r = m.step(h, n, N)
        if r is None: print("the walk reaches the top at rebuild", k); return
        b, n2, N2, j = r
        lone, top = stretch(N)
        if k >= 20:
            mins = [min(mins[0], lone[0]), min(mins[1], lone[1])]
            if j > top: past.append((k, N.bit_length(), j, top, lone))
        h, n, N = b, n2, N2
    print("rebuilds", T, "counter digits", N.bit_length())
    print("fewest lone ones above the highest block or dense part (rebuild >= 20), even / odd positions:", mins)
    print("walks that read past it:", len(past))
    for x in past: print("  rebuild %d: %d digits, walk %d, obstacle top %d, lone ones above %s" % x)


if __name__ == "__main__":
    main()
