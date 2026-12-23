"""The round of the hole-wandering machines as arithmetic.

A state is (S, frame, B): S a stack of pair runs, bottom first, each item [n, sep] with sep 'B' (the left end),
'M' (a 0 below the run, a mark) or 'S' (a 1 below the run, a seam); frame is True when a single 1 lies on top of the
stack; B is the list of blocks of 1s to the right of the head (single 0s between them).  The configuration is a stop
point of the Turing machine: E on a 0, the blocks to its right, and to its left, for each item, its separator cell
and then (1 0)^n, then the single 1 if frame.

step() makes one stop-to-stop move in place and returns (kind, frame, machine steps); it raises Degenerate outside
the domain of the rules.  The rules and their domain are exactly the function `next` of lean/Atm.lean, where each
move is proved to be a run of the Turing machine (`next_sound`).  The step counts are fitted and checked by
atmtest.py, not proved.

The moves named pop_seam_*, split1_*, split0_*, three*, open_end3, open_end1 and open_land1 are the short-run
rules: a seam on a run of no pair or one pair, three 1s in a row, a last block of 3 or 1 met on an even stretch, a
landing from one pair over a mark; a landing may be on a block of one or two cells.  The run from blank tape has not used them.

Machines: 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA, and 1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB, which differs
in two places: an odd stretch at the right end leaves one pair less and blocks [4, 3] (not [3, 3]), and crossing
into a block of a single cell halts (so a crossed block needs two cells).
"""

MACHINES = {
    "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA": dict(odd_loss=1, odd_blocks=(3, 3), cross_min=1, ns="H97059"),
    "1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB": dict(odd_loss=2, odd_blocks=(4, 3), cross_min=2, ns="H77933"),
}
START = ([], False, [12, 6])   # the third round start, 284 steps from blank tape (both machines)
START_STEPS = 284


class Degenerate(Exception):
    pass


def cells(S, frame):
    """the left part, left to right"""
    out = []
    for n, sep in S:
        if sep == 'M':
            out.append(0)
        elif sep == 'S':
            out.append(1)
        out += [1, 0] * n
    if frame:
        out.append(1)
    return out


def step(S, frame, B, P):
    """one move; P = MACHINES[machine]"""
    if frame:
        if not S or len(B) < 2 or B[0] < 1 or B[1] < 1:
            raise Degenerate('frame move without two blocks')
        r, sep = S[-1]
        b = B[0]
        if r >= 2:
            S[-1][0] -= 2; B[0] += 1; B[1] += 3
            return 'pop', True, 10 + 6 * b
        if r == 1:
            if sep == 'M':
                S.pop(); B[0] += 1; B[1] += 3
                return 'pop_mark', False, 10 + 6 * b
            if sep == 'S':
                if S[-2][0] >= 1:
                    S.pop(); S[-1][0] -= 1; B[0] += 2; B[1] += 3
                    return 'pop_seam', True, 11 + 6 * b
                # the run below is empty: its separator decides
                low = S[-2][1]
                if low == 'B':
                    del S[:]; B[0] += 2; B[1] += 3
                    return 'pop_seam_end', False, 11 + 6 * b
                if low == 'M':
                    S.pop(); S.pop(); B[0] += 2; B[1] += 3
                    return 'pop_seam_mark', False, 11 + 6 * b
                if S[-3][0] < 1:
                    if S[-3][1] == 'B':
                        del S[:]; B[0] += 3; B[1] += 3
                        return 'pop_seam2_end', False, 12 + 6 * b
                    if S[-3][1] == 'M':
                        S.pop(); S.pop(); S.pop(); B[0] += 3; B[1] += 3
                        return 'pop_seam2_mark', False, 12 + 6 * b
                    raise Degenerate('seam pop on three empty runs')
                S.pop(); S.pop(); S[-1][0] -= 1; B[0] += 3; B[1] += 3
                return 'pop_seam_seam', True, 12 + 6 * b
            del S[:]; B[0] += 1; B[1] += 3
            return 'last', False, 10 + 6 * b
        if sep == 'M':
            if len(S) < 2 or S[-2][0] < 1:
                raise Degenerate('mark pop on an empty run')
            S.pop(); S[-1][0] -= 1; B[1] += 3
            return 'pop0_mark', True, 9 + 6 * b
        if sep == 'S':
            if S[-2][0] >= 2:
                S.pop(); S[-1][0] -= 2; B[:] = [1, b + 3] + B[1:]
                return 'split', True, 11
            n, low = S[-2]
            if n == 1:
                if low == 'B':
                    del S[:]; B[:] = [1, b + 3] + B[1:]
                    return 'split1_end', False, 11
                if low == 'M':
                    S.pop(); S.pop(); B[:] = [1, b + 3] + B[1:]
                    return 'split1_mark', False, 11
                if S[-3][0] < 1:
                    if S[-3][1] == 'B':
                        del S[:]; B[:] = [2, b + 3] + B[1:]
                        return 'split1_seam_end', False, 12
                    if S[-3][1] == 'M':
                        S.pop(); S.pop(); S.pop(); B[:] = [2, b + 3] + B[1:]
                        return 'split1_seam_mark', False, 12
                    raise Degenerate('split on a run of 1 over two seams on empty runs')
                S.pop(); S.pop(); S[-1][0] -= 1; B[:] = [2, b + 3] + B[1:]
                return 'split1_seam', True, 12
            if low == 'B':
                del S[:]; B[0] += 3; B[1] += 3
                return 'split0_end', False, 36 + 6 * b
            if low == 'M' and S[-3][0] >= 4:
                S.pop(); S.pop(); S[-1][0] -= 3; B[:] = [1, b + 6] + B[1:]
                return 'split0_mark', True, 20
            if low == 'S' and len(S) >= 3:
                # three 1s in a row: a block of 3 appears behind a new first block, the old first block stays
                n3, sp3 = S[-3]
                if n3 >= 2:
                    S.pop(); S.pop(); S[-1][0] -= 2; B[:] = [1, 3] + B
                    return 'three', True, 12
                if n3 == 1 and sp3 == 'B':
                    del S[:]; B[:] = [1, 3] + B
                    return 'three1_end', False, 12
                if n3 == 1 and sp3 == 'M':
                    S.pop(); S.pop(); S.pop(); B[:] = [1, 3] + B
                    return 'three1_mark', False, 12
                if n3 == 1 and S[-4][0] >= 1:
                    S.pop(); S.pop(); S.pop(); S[-1][0] -= 1; B[:] = [2, 3] + B
                    return 'three1_seam', True, 13
                if n3 == 0 and sp3 == 'B':
                    del S[:]; B[:] = [3, b + 3] + B[1:]
                    return 'three0_end', False, 37
                raise Degenerate('three 1s in a row on a short run')
            raise Degenerate('split on an empty run over a mark on a short run')
        del S[:]; B[1] += 3
        return 'last0', False, 9 + 6 * b
    # an opening
    if not B or B[0] < 1:
        raise Degenerate('opening without a first block')
    if S:
        if S[-1][0] < 1:
            raise Degenerate('opening on an empty run')
        S[-1][0] -= 1; S.append([1, 'S'])
    else:
        S.append([1, 'B'])
    i = 0; s = B[0]; crossed = 0; swept = 0
    while True:
        last = (i == len(B) - 1)
        swept += s
        if s % 2 == 1 and not last:
            if B[i + 1] < P['cross_min']:
                raise Degenerate('crossing into a block of %d' % B[i + 1])
            S[-1][0] += s // 2; S.append([1, 'M']); crossed += 1; i += 1; s = B[i] - 1
            continue
        t = S[-1][0] + s // 2
        if s % 2 == 1:
            if t < P['odd_loss']:
                raise Degenerate('odd end on a short run')
            S[-1][0] = t - P['odd_loss']; B[:] = list(P['odd_blocks'])
            return 'open_oddend', True, 36 + 3 * crossed + 2 * swept
        if not last:
            c = B[i + 1]
            if c < 1 or t < 1 or (t == 1 and S[-1][1] != 'M'):
                raise Degenerate('landing on a block of %d from a run of %d' % (c, t))
            rest = B[i + 2:]
            if rest:
                rest[0] += 3
            else:
                rest = [3]
            if t == 1:
                # one pair over a mark (a block of one cell was crossed): the mark goes too, the run below opens
                S.pop(); B[:] = [c] + rest
                return 'open_land1', False, 8 + 3 * crossed + 2 * swept + 6 * c
            S[-1][0] = t - 2; B[:] = [c] + rest
            return 'open_land', True, 8 + 3 * crossed + 2 * swept + 6 * c
        if t < 4:
            # a last block of 3 met after a crossing: the run under the mark loses three pairs
            if t == 2 and S[-1][1] == 'M':
                r = end3(S)
                if r:
                    B[:] = r[2]
                    return r[0], r[1], r[3] + 3 * crossed + 2 * swept
            if t == 3 and S[-1][1] == 'M':
                S.pop(); B[:] = [1, 6]
                return 'open_end5', False, 18 + 3 * crossed + 2 * swept
            if t == 1 and S[-1][1] == 'M' and S[-2][0] >= 2:
                S.pop(); S[-1][0] -= 2; B[:] = [4, 3]
                return 'open_end1', True, 35 + 3 * crossed + 2 * swept
            raise Degenerate('even end on a short run')
        S[-1][0] = t - 4; B[:] = [1, 6]
        return 'open_evenend', True, 18 + 3 * crossed + 2 * swept


def end3(S):
    """an even stretch of 2 at the right end after a crossing (a last block of 3): by the run under the mark (u pairs
    on separator sp) and what lies below it.  Changes S; returns (kind, frame, blocks, steps) or None."""
    u, sp = S[-2]
    if u >= 3:
        S.pop(); S[-1][0] -= 3
        return 'open_end3', True, [1, 9], 27
    below = S[-3] if len(S) >= 3 else None
    if u == 2:
        if sp == 'B':
            del S[:]
            return 'open_end3_2end', False, [1, 9], 27
        if sp == 'M':
            S.pop(); S.pop()
            return 'open_end3_2mark', False, [1, 9], 27
        if below[0] >= 1:
            S.pop(); S.pop(); S[-1][0] -= 1
            return 'open_end3_2seam', True, [2, 9], 28
        if below[1] == 'B':
            del S[:]
            return 'open_end3_2seam_end', False, [2, 9], 28
        if below[1] == 'M':
            S.pop(); S.pop(); S.pop()
            return 'open_end3_2seam_mark', False, [2, 9], 28
        return None
    if u == 1:
        if sp == 'B':
            del S[:]
            return 'open_end3_1end', False, [9, 3], 88
        if sp == 'M':
            return None
        if below[0] >= 2:
            S.pop(); S.pop(); S[-1][0] -= 2
            return 'open_end3_1seam', True, [1, 3, 6], 28
        if below[0] == 1 and below[1] == 'B':
            del S[:]
            return 'open_end3_1seam_end', False, [1, 3, 6], 28
        if below[0] == 1 and below[1] == 'M':
            S.pop(); S.pop(); S.pop()
            return 'open_end3_1seam_mark', False, [1, 3, 6], 28
        if below[0] == 0 and below[1] == 'B':
            del S[:]
            return 'open_end3_1seam_end0', False, [3, 9], 53
    return None


def run(P, nrounds, on_round=None, state=None, steps=START_STEPS):
    """run with plain pops batched; on_round(steps, B) at each round start; returns (S, frame, B, steps)"""
    S, frame, B = state if state else ([], False, list(START[2]))
    n = 0
    while True:
        if not S and not frame:
            n += 1
            if on_round:
                on_round(steps, B)
            if n > nrounds:
                return S, frame, B, steps
        if frame and S[-1][0] >= 4 and len(B) >= 2 and B[0] >= 1 and B[1] >= 1:
            j = S[-1][0] // 2 - 1
            steps += j * (10 + 6 * B[0]) + 3 * j * (j - 1)
            S[-1][0] -= 2 * j; B[0] += j; B[1] += 3 * j
            continue
        _, frame, st = step(S, frame, B, P)
        steps += st


def moves(P, k):
    """the state after exactly k moves from START (no batching)"""
    S, frame, B = [], False, list(START[2])
    for _ in range(k):
        _, frame, _ = step(S, frame, B, P)
    return S, frame, B


if __name__ == "__main__":
    import sys
    m = sys.argv[1]; P = MACHINES[m]; n = int(float(sys.argv[2]))
    try:
        run(P, n, on_round=lambda st, B: print(st, B))
    except Degenerate as e:
        print('DEGENERATE', e)
