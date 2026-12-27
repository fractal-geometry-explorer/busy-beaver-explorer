"""Reads one line of c/end_dump.c and follows the trip from the right end back to its turning point.  Between two first
arrivals of the head in state D the cells read must form one of the five words of the rules back_* in
lean/StreamRules.lean, with the cells the rule needs on both sides.  Prints how far from the right end the rules hold,
where the trip turns (the head 60 cells right of its furthest cell to the left), and how many words each rule took.

    gcc -O2 -o /tmp/end_dump c/end_dump.c && /tmp/end_dump MACHINE 1e8 | python3 py/stream_back.py
"""
import re
import sys
from collections import Counter
from stream_rules import BACK, M, back_pattern

table = {}
for i, w in enumerate(M.split("_")):
    for b in (0, 1):
        x = w[3 * b:3 * b + 3]
        table[i, b] = None if x[0] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)
step, state, head, word = sys.stdin.read().split()
t = [int(c) for c in word] + [0] * 60
before = t[:]
p, q, front, arrivals = int(head), "ABCDEF".index(state), int(head), []
pats = [(name, *back_pattern(lhs)) for name, lhs, _ in BACK]
while True:
    if p < front:
        front = p
        if q == 3:
            arrivals.append((p, "".join(map(str, t[max(0, p - 8):p])), "".join(map(str, t[p:p + 80]))))
    a = table[q, t[p]]
    assert a is not None, "halt"
    if p - front > 60:
        turn = front
        break
    t[p], p, q = a[0], p + a[1], a[2]
used, done = Counter(), turn
for (right, behind, ahead), (left, _, _) in zip(arrivals, arrivals[1:]):
    hit = [name for name, lp, rp in pats if behind.endswith(lp) and re.match(rp, ahead) and right - left == len(lp)]
    if len(hit) != 1:
        done = right
        break
    used[hit[0]] += 1
end = int(head)
print(f"step {int(step):,}: the rules back hold from the right end over {end - done:,} cells ({sum(used.values()):,} words: "
      f"{dict(sorted(used.items()))}); the trip turns {end - turn:,} cells from the right end")
