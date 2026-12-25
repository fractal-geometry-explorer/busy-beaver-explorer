"""Reads one line of c/stream_dump.c and checks the stream against the rules of lean/StreamRules.lean.

The trip right is followed cell by cell from the dumped state.  At every 0 in front of a run of 1s the phase (state and
cells behind the head) must be one of the seven of the rules, the run must be one the rule allows, and the next phase must
be the one the rule gives.  The first 40 cells are skipped (the head may enter the dumped part in any phase).

    gcc -O2 -o /tmp/stream_dump c/stream_dump.c && /tmp/stream_dump MACHINE 1e8 4000 | python3 py/stream.py
"""
import re
import sys
from collections import Counter
from stream_rules import CARRY_RE, M, RULES

table = {}
for i, w in enumerate(M.split("_")):
    for b in (0, 1):
        x = w[3 * b:3 * b + 3]
        table[i, b] = None if x[0] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)
step, state, behind, word = sys.stdin.read().split()
runs = Counter(len(r) for r in word.split("0")[1:-1])
assert "00" not in word, "00 in the stream"
tape = [int(c) for c in behind + word] + [0] * 50
p, q, seen, phases = 6, "ABCDEF".index(state), set(), []
while p < 6 + len(word):
    if p not in seen:
        seen.add(p)
        if tape[p] == 0 and p >= 46:
            phases.append((p, "ABCDEF"[q], "".join(map(str, tape[max(0, p - 40):p]))))
    a = table[q, tape[p]]
    assert a is not None, "halt"
    tape[p], p, q = a[0], p + a[1], a[2]
used = Counter()
for (p0, s, w), (p1, s1, w1) in zip(phases, phases[1:]):
    k = p1 - p0 - 1
    if s == "C" and w.endswith("1010") and k == 1:
        assert re.search(CARRY_RE, w) and (s1, w1[-4:]) == ("E", "0100"), (p0, s, w, k)
        used["carry"] += 1
        continue
    hit = [r for r in RULES if r[0] == s and w.endswith(r[1]) and r[2] == k]
    assert len(hit) == 1, (p0, s, w, k)
    r = hit[0]
    assert (s1, w1[-4:]) == (r[3], r[4][-4:]), (p0, s, w, k, s1, w1)
    used[r[:3]] += 1
print(f"step {int(step):,}: stream of {len(word):,} cells, runs of 1s {dict(sorted(runs.items()))}, no 00; "
      f"{sum(used.values()):,} runs crossed by the rules, {len(used)} of the 17 rules used")
