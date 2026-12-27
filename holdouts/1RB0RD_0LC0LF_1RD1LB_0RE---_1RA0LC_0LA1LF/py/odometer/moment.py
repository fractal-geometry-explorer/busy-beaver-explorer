"""The run-out of the second kind after the next irregular block has come to the front: how far away are all the old blocks?

    python3 py/odometer/moment.py /tmp/after.txt        (a list written by irregular.py)

Prints u = y / 8 mod 4^12 of the blocks that are left when 13 words of the first block are left (left end 10), just after a birth."""
import sys
from irregular import load
from frontlist import follow

head, rows, last = load(sys.argv[1]); what, vis, x = follow(head, rows, last); assert what == 'front' and x['n1'] % 4 == 0 and x['L'] == 2
stop = vis + x['n1'] // 4 - 2 - 1
_, now, (L, n1, rows) = follow(head, rows, last, stop, []); assert (L, n1) == (1, 13)
ys = {y for _, y, _ in rows[:-1]}; assert all(y % 8 == 0 for y in ys)
print('visit about 2^%d,' % now.bit_length(), len(ys), 'old blocks, wall behind the first block', rows[0][0], ', phase', head[3] ^ (now - head[0]) % 2)
print('u mod 4^30 takes', len({y // 8 % 4 ** 30 for y in ys}), 'values; u mod 4^12 =', min(y // 8 % 4 ** 12 for y in ys))
