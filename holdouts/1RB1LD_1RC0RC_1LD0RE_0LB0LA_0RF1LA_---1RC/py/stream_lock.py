"""Reads one line of c/end_dump.c, follows the trip back to its turning point and then the trip right to the right end.
Prints from how many cells right of the turning point on the trip right follows the 17 rules of lean/StreamRules.lean
(phase and run, see py/stream_rules.py) up to the right end, and where the phases before do not fit.

    /tmp/end_dump MACHINE 1e8 | python3 py/stream_lock.py
"""
import re,sys
from stream_rules import M, RULES, CARRY_RE
table = {}
for i, w in enumerate(M.split("_")):
    for b in (0, 1):
        x = w[3 * b:3 * b + 3]
        table[i, b] = None if x[0] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)
step, state, head, word = sys.stdin.read().split()
t = [int(c) for c in word] + [0] * 60
p, q, front = int(head), "ABCDEF".index(state), int(head)
while p - front <= 60:
    front = min(front, p)
    a = table[q, t[p]]; t[p], p, q = a[0], p + a[1], a[2]
tp=front
# now the head is 60 right of tp on its way right; restart: we need the right sweep from tp. Re-simulate: rerun from scratch storing first right-arrivals after the turn
t = [int(c) for c in word] + [0] * 60
p, q, front = int(head), "ABCDEF".index(state), int(head)
while p != tp: a = table[q, t[p]]; t[p], p, q = a[0], p + a[1], a[2]
# from the first arrival at tp, follow until right end, record first arrivals going right
rf=tp; seen=set(); ph=[]
end=int(head)
while p < end:
    if p>rf:
        rf=p
        if t[p]==0: ph.append((p,"ABCDEF"[q],"".join(map(str,t[max(0,p-40):p]))))
    a = table[q, t[p]]; t[p], p, q = a[0], p + a[1], a[2]
# find the first index from which all consecutive phase pairs follow the rules
ok=[]
for (p0, s, w), (p1, s1, w1) in zip(ph, ph[1:]):
    k=p1-p0-1
    if s=="C" and w.endswith("1010") and k==1: good = bool(re.search(CARRY_RE,w)) and (s1,w1[-4:])==("E","0100")
    else:
        hit=[r for r in RULES if r[0]==s and w.endswith(r[1]) and r[2]==k]
        good = len(hit)==1 and (s1,w1[-4:])==(hit[0][3],hit[0][4][-4:])
    ok.append((p0,good))
bad=[p0 for p0,g in ok if not g]
last_bad=max(bad) if bad else tp
print(f"step {int(step):,}: turn {end - tp:,} cells from the right end; the rules hold from {last_bad - tp} cells right of the turn to the right end")
