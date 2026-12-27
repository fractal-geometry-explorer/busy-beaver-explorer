"""When does the head come back over a gap?  Tests the exact rule on rows of blocks.

State D stands behind a long gap, with blocks `(10)^b 00` to its right and an endless block at the end.  Its return is the number of gap pairs that it
uses up before it runs away into the endless block.  The rule: a first block at least as long as the return from behind it stops the head (the
return is then 1), and a shorter first block never does.

usage: block_rows.py [rows]     (200,000 rows: ten seconds)
"""
import random
import sys

from gap_bound import depth


def back(row, gap=1200):
    pairs = depth(row, gap)[0]
    assert pairs < gap
    return pairs


def main():
    rows = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    random.seed(2)
    stopped = passed = done = 0
    steepest = 0, []
    while done < rows:
        row, behind = [], back([])
        for _ in range(random.randrange(2, 8)):
            first = random.choice((random.randrange(4), random.randrange(behind + 3), max(0, behind - random.randrange(1, 7)), random.randrange(20)))
            row = [first] + row
            now = back(row)
            done += 1
            if first >= behind:
                assert now == 1, row
                stopped += 1
            else:
                assert now > 1, row
                passed += 1
                steepest = max(steepest, (now / (2 * sum(b + 1 for b in row)), row))
            assert now <= 2 * sum(b + 1 for b in row), row
            behind = now
            if behind > 250:
                break
    print(f'{done} rows: {stopped} stopped by a long enough first block, {passed} came back over a shorter one, no exception')
    print(f'return never more than twice the pairs behind the gap; closest {steepest[0]:.3f} for {steepest[1]}')


if __name__ == '__main__':
    main()
