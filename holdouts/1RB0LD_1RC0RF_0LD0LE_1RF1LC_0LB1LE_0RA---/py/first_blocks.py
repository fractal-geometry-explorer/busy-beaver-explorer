"""Follow the first blocks of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- until one ends at a digit of even width.

In the small list (left_event in list_model.py) nothing on the right of a block changes when it is empty, so the blocks
of an old list decide the next first blocks alone, without the blocks that are made later.  From one first block to the
next, a block u that has seen k empty blocks on its left loses 4^-k of its present value per left-end visit; `phase` does a
whole such stretch with exact integers.

usage: left_events 3.2e6 3178918 FILE; first_blocks.py FILE
"""
import bisect
import sys


def phase(visits, blocks, bits=64):
    """`visits` left-end visits for the list of (label, u): the blocks that are left, and their values.
    times: when blocks run out, in order; g[k]: the largest value (times 2^bits) that is empty by times[k-1].
    If more than bits / 2 blocks run out, the stretch is done again with twice the bits."""
    times, g, out = [], [0], []
    end = visits << bits
    for label, u in blocks:
        value = u << bits
        if value > end:
            shift = bits - 2 * len(times)
            left = (value - end) >> shift
            assert left << shift == value - end
            out.append((label, left))
            continue
        k = bisect.bisect_right(g, value) - 1
        shift = bits - 2 * k
        more = (value - g[k]) >> shift
        assert more << shift == value - g[k]
        t = (times[k - 1] if k else 0) + more
        if 2 * len(times) + 2 > bits:
            return phase(visits, blocks, 2 * bits)
        i = bisect.bisect_right(times, t)
        times.insert(i, t)
        del g[i + 1:]
        for j in range(i, len(times)):
            g.append(g[j] + ((times[j] - (times[j - 1] if j else 0)) << (bits - 2 * j)))
        end = g[-1] + ((visits - times[-1]) << (bits - 2 * len(times)))
    return out


def main():
    blocks = []
    with open(sys.argv[1]) as f:
        for line in f:
            label, high, low = map(int, line.split())
            blocks.append((label, high << 60 | low))
    # the first block of the other parity that is larger than everything on its left outlasts all of it
    top = 0
    for i, (label, u) in enumerate(blocks):
        if u > top:
            top = u
            if label % 2:
                blocks = blocks[:i + 1]
                break
    else:
        print("no block of the other parity outlasts everything on its left")
        return
    print("block", len(blocks), "from the left has the other parity and outlasts everything before it", flush=True)
    here, ends, visits = 0, 0, 0
    while True:
        label, u = blocks[0]
        e = label - here - 1
        if e % 2 == 0:
            print("even width", e, "after", ends, "more first blocks, about 2^%d left-end visits" % (visits.bit_length() - 1))
            return blocks, e
        rest = phase(2 * e + 1, [(a, 4 * v) for a, v in blocks[1:]])
        first = 3 * u - (3 * e + 1) // 2
        if first <= 0:
            print("a first block is used up before its digit, after", ends, "more first blocks")
            return
        blocks = phase(first, rest)
        visits += 2 * e + 1 + first
        here = label
        ends += 1
        if ends <= 2 or ends % 500 == 0:
            print(ends, "width", e, "blocks left", len(blocks), "next first block" if ends <= 2 else "", first if ends <= 2 else "",
                  flush=True)


if __name__ == "__main__":
    main()
