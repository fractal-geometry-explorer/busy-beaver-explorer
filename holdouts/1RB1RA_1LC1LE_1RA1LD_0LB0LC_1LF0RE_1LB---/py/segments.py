#!/usr/bin/env python3
"""Find and check the finite segments used in lean/Macro.lean (1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---).

Each segment is a start configuration (left word nearest first, right word head first, state) and an end
configuration; the words are followed by unknown frame cells, and the run must reach the end without reading a frame
cell.  Prints the step counts, which are the numbers in the Lean lemmas (where the kernel checks them again by rfl).
"""
M = "1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---"
T = {}
for s, grp in enumerate(M.split('_')):
    for r in range(2):
        t = grp[3 * r:3 * r + 3]
        if t[2] != '-':
            T[(s, r)] = (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
FRAME = 9


def find(lw, rw, st, elw, erw, est, maxn=10000):
    """steps from (lw | rw, st) to (elw | erw, est), never reading a frame cell; None if not reached"""
    tape = list(reversed(lw)) + [FRAME] * 0 + list(rw)
    tape = [FRAME] + tape + [FRAME]
    h = len(lw) + 1
    S = "ABCDEF".index(st)
    for n in range(maxn + 1):
        if n > 0 and "ABCDEF"[S] == est:
            left = list(reversed(tape[1:h]))
            right = tape[h:-1]
            if left == list(elw) and right == list(erw):
                return n
        r = tape[h]
        if r == FRAME or (S, r) not in T:
            return None
        w, d, ns = T[(S, r)]
        tape[h] = w
        h += d
        S = ns
    return None


Z = [0, 0, 0, 0]
SEGMENTS = [
    # name, start left, start right, state, end left, end right, state
    ("w_stop", [1], [1, 0, 1, 0], 'A', [], [1, 1, 1, 1, 1], 'D'),
    ("w_a_o", [1], [1, 1, 1, 1], 'A', [1, 1, 1, 1, 1], [], 'A'),
    ("w_d_o", [1, 1, 1, 1], [1], 'D', [], [1, 1, 0, 1, 0], 'D'),
    ("w_a_t", [1], [1, 0, 1, 1, 1, 1, 1, 0], 'A', [1, 1, 1, 1, 0, 0, 0, 1, 1], [], 'A'),
    ("w_d_t", [1, 1, 1, 0, 0, 0, 1, 1], [1], 'D', [], [1, 1, 0, 1, 1, 1, 1, 1, 0], 'D'),
    ("l_pro", [1, 1, 1, 0, 0, 0], [1], 'D', [0, 0, 0], [1, 0, 1, 0], 'C'),
    ("l_u1", [0, 0, 0, 1, 0, 0, 0], [1, 0, 1, 0], 'C', [0, 0, 0], [1, 0, 1, 1, 1, 1, 1, 0], 'C'),
    ("l_u", [0, 0, 0, 1], [1, 0, 1, 1, 1], 'C', [], [1, 0, 1, 1, 1, 1, 1, 1, 1], 'C'),
    ("l_s1", [0] * 7, [1, 0, 1, 1, 1], 'C', [0] * 8 + [1, 0, 0, 0], [], 'E'),
    ("l_s2", [0], [1, 1, 0], 'E', [1, 1, 1], [1], 'A'),
    ("l_s0", [0] * 7, [1, 0, 1, 0], 'C', [1, 1, 1, 0, 0, 0, 1, 0, 0, 0], [1], 'A'),
    ("l_e (one copy)", [], [1, 1, 1, 1], 'E', [0, 0, 0, 0], [], 'E'),
]
# the overflow segments run onto blank tape: give them explicit zeros on the left
OVERFLOW = [
    ("ov_1", [0, 0, 0, 1, 1] + [0] * 16, [1, 0, 1, 1, 1], 'C', [0] * 12 + [1, 1] + [0] * 12, [], 'E'),
    ("ov_0", [0, 0, 0, 1, 1] + [0] * 16, [1, 0, 1, 0], 'C', [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] + [0] * 12, [1], 'A'),
]

if __name__ == "__main__":
    ok = True
    for name, lw, rw, st, elw, erw, est in SEGMENTS + OVERFLOW:
        n = find(lw, rw, st, elw, erw, est)
        print(f"{name:16s} {n}")
        ok &= n is not None
    print("all segments found" if ok else "SOME SEGMENT FAILED")
