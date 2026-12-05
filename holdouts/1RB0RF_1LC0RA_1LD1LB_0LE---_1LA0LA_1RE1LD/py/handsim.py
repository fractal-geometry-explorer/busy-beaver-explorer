"""Cycle map of 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD from the block rules alone (no simulation).

Configuration at a round start:  0^inf W 1 B> 1 (01)^q 1^r 0^inf  with W a word of blocks, written as a list of
('O',) = 1, ('P', c) = (01)^c, ('Z', c) = 0^c in normal form (no two P or two Z next to each other, no Z before O,
no empty block, W starts with O).  Each rule below rewrites the end of W and (q, r); every rule is a theorem in
lean/EPhase.lean (or Rules.lean) for every value of its variables and every tape further left.

usage: python3 handsim.py CYCLES [SECONDS] [START]
START: A (this machine, default), C or E: the same table started in state C or E from blank tape, which are the
holdouts 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB and 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE (mirrored and
renamed); their runs reach the round starts  1 (01)^7, (1, 0)  at step 126 and  1 (01)^5, (1, 0)  at step 76.
Prints each round start with W empty and q = 1 (from this machine's start these are exactly the blank-tape
configurations  0^inf C> 1^n 0^inf  of the README, 5 steps later, with r = n+1), with its step number.

The rules (Lean names; Rules.lean for the first five, EPhase.lean for the rest):
  x_round, x_restart      W P(a+2) | q, r+2 -> W P(a) | q+3, r       W P(a+1) | q, 0 -> W P(a) | 1, 2q+2
  z_round, z_round2, b_round   W Z(a+2) | q, r+2 -> W Z(a) | q+2, r  (also with blank tape as W)
  z_restart, b_restart    W Z(a+5) | q, 0 -> W Z(a) | 1, 2q+5         (blank W: passes through C(2q+4))
  end_restart             1 | q, 0 -> (empty) | 1, 2q+2
  plant                   W | q, 1 -> W 1 P(q) | 1, 0
  spawn_*  (r >= 3)       the head block meets a single 01 after >= 8 zeros (zp), a separator 1 after copies (p) or
                          the leading 1 (end): its copies are planted, and either one 1 is used (q even for zp and end,
                          odd for p: ... P(..) Z1 | 1, r-1) or all r-1 remaining ones become zeros (... P(..) Z(r-1) | 1, 0)
  merge_*                 the head block meets a planted block again and swallows it (q grows by its size + 2..5)
Every rule takes the steps given below; a halt could only come from a round start that no rule covers (Stuck).
lean/Blocks.lean states the same rules as the relation `Move` (word nearest block first) and proves that an endless
run of them means no halt, and one ending at `W Z2 | (q, 0)` (W ending in 1) means a halt."""
import sys, time

def norm(w):
    out = []
    for b in w:
        if b[0] != 'O' and b[1] == 0: continue
        out.append(list(b))
        while len(out) >= 2:
            a, c = out[-2], out[-1]
            if a[0] == c[0] and a[0] in 'PZ':
                a[1] += c[1]; out.pop()
            elif a[0] == 'Z' and c[0] == 'O':
                out.pop(); a[1] -= 1
                if a[1] == 0: out.pop()
                out.append(['P', 1])
            else: break
    return [tuple(x) for x in out]

class Stuck(Exception): pass

SINGLE = False   # one round per call (for the round-by-round check against c/rtrace.c)

def step(w, q, r):
    """One rule (or a run of one rule). Returns (w, q, r, steps, rule name)."""
    W = w; n = len(W)
    last = W[-1] if n else None
    # --- runs of the counter rules (x_round, x_restart, z_round, z_restart, plant handled below)
    if last and last[0] == 'P' and (last[1] >= 2 and r >= 2):
        k = 1 if SINGLE else min(last[1] // 2, r // 2)
        return W[:-1] + [('P', last[1] - 2*k)], q + 3*k, r - 2*k, k*(6*q + 18) + 9*k*(k-1), 'x_round'
    if last and last[0] == 'P' and r == 0:
        return W[:-1] + [('P', last[1] - 1)], 1, 2*q + 2, 4*q + 12, 'x_restart'
    if (last is None or (last[0] == 'Z' and last[1] >= 2)) and r >= 2:
        k = r // 2 if last is None else min(last[1] // 2, r // 2)
        if SINGLE: k = 1
        rest = W if last is None else W[:-1] + [('Z', last[1] - 2*k)]
        return rest, q + 2*k, r - 2*k, k*(6*q + 10) + 6*k*(k-1), 'z_round'
    if (last is None or (last[0] == 'Z' and last[1] >= 5)) and r == 0:
        rest = W if last is None else W[:-1] + [('Z', last[1] - 5)]
        return rest, 1, 2*q + 5, 4*q + 11, 'z_restart'
    if r == 0 and W == [('O',)]:
        return [], 1, 2*q + 2, 4*q + 12, 'end_restart'
    if r == 1:
        return W + [('O',), ('P', q)], 1, 0, 2*q + 9, 'plant'
    if r < 2: raise Stuck((W[-4:], q, r))
    t = [b[0] for b in W[-5:]]
    # --- spawns (r >= 3; at the left end with q even also r = 2)
    if r == 2 and not (t == ['O'] and n == 1 and q % 2 == 0) and (t[-1:] == ['O'] or t[-2:] == ['Z', 'P'] and W[-1][1] == 1):
        raise Stuck((W[-5:], q, r))
    if t[-2:] == ['Z', 'P'] and W[-1][1] == 1 and W[-2][1] >= 8:
        a = W[-2][1] - 8
        if q % 2 == 0: return W[:-2] + [('Z', a), ('P', q + 4), ('Z', 1)], 1, r - 1, 13*q + 51, 'spawn_zp_even'
        return W[:-2] + [('Z', a), ('P', q + 5), ('Z', r - 1)], 1, 0, 13*q + 3*r + 52, 'spawn_zp_odd'
    if t[-1:] == ['O']:
        if n == 1:   # the left end:  $ 1
            if q % 2 == 1: return W + [('P', q + 4), ('Z', r - 1)], 1, 0, 13*q + 3*r + 52, 'spawn_end_odd'
            return W + [('P', q + 3), ('Z', 1)], 1, r - 1, 13*q + 51, 'spawn_end_even'
        if t[-2] == 'P':
            a = W[-2][1] - 1
            if q % 2 == 1: return W[:-2] + [('P', a), ('O',), ('P', q), ('Z', 1)], 1, r - 1, 13*q + 24, 'spawn_p_odd'
            return W[:-2] + [('P', a), ('O',), ('P', q + 1), ('Z', r - 1)], 1, 0, 13*q + 3*r + 25, 'spawn_p_even'
    # --- merges: the head block swallows a planted block
    if t[-3:] == ['Z', 'P', 'Z'] and W[-1][1] == 1:
        return W[:-3] + [('Z', W[-3][1] - 1)], q + W[-2][1] + 2, r - 2, 6*q + 4*W[-2][1] + 10, 'merge_zpz'
    if t[-3:] == ['O', 'P', 'Z'] and W[-1][1] == 1:
        b = W[-2][1]
        if n == 3: return [], q + b + 3, r - 2, 6*q + 4*b + 14, 'merge_end_pz'
        if t[-4] == 'P' and W[-4][1] >= 2:
            return W[:-4] + [('P', W[-4][1] - 2)], q + b + 4, r - 2, 6*q + 4*b + 22, 'merge_ppz'
    if t[-2:] == ['O', 'P'] and W[-1][1] == 1:
        if n == 2: return [], q + 3, r - 2, 6*q + 18, 'merge_end_p1'
        if t[-4:-2] == ['Z', 'P']:
            b = W[-3][1]
            return W[:-4] + [('Z', W[-4][1] - 1)], q + b + 3, r - 2, 6*q + 4*b + 18, 'merge_zp1'
        if t[-5:-2] == ['P', 'O', 'P'] and W[-5][1] >= 2:
            b = W[-3][1]
            return W[:-5] + [('P', W[-5][1] - 2)], q + b + 5, r - 2, 6*q + 4*b + 30, 'merge_pp1'
        if t[-4:-2] == ['O', 'P'] and n == 4:
            b = W[-3][1]
            return [], q + b + 4, r - 2, 6*q + 4*b + 22, 'merge_end_pp1'
    raise Stuck((W[-5:], q, r))

def main(argv):
    ncyc = int(argv[0]); tl = float(argv[1]) if len(argv) > 1 else 60
    p0, s = {'A': (3, 39), 'C': (7, 126), 'E': (5, 76)}[argv[2] if len(argv) > 2 else 'A']
    w = [('O',), ('P', p0)]; q, r = 1, 0
    t0 = time.time(); c = 0; nst = 0; used = {}
    while c < ncyc and time.time() - t0 < tl:
        w, q, r, n, name = step(w, q, r); w = norm(w); s += n; nst += 1
        used[name] = used.get(name, 0) + 1
        if not w and q == 1:
            c += 1
            print(f"cycle {c}: n = {r - 1} at step {s - 5}  ({nst} rule applications, {len(str(s))} digits)", flush=True)
    print(used, file=sys.stderr)

if __name__ == "__main__":
    main(sys.argv[1:])
