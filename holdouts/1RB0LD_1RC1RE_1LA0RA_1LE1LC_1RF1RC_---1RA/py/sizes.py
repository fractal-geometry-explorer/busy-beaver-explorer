"""The map on sizes of lean/SizeMap.lean, and how close the run comes to the halting sizes.

A state is a mode and two lists of numbers (lean/StackMap.lean), kept as stacks of runs [number, copies], nearest last.

usage: python3 sizes.py check           every operation against single moves of the map, from blank tape and from random lists
       python3 sizes.py run SECONDS     a run from blank tape: how often each case occurs, and the last blocks
"""
import collections
import random
import sys
import time


def push(X, v, copies=1):
    if copies > 0:
        if X and X[-1][0] == v:
            X[-1][1] += copies
        else:
            X.append([v, copies])


def pop(X):
    v, copies = X[-1]
    if copies == 1:
        X.pop()
    else:
        X[-1][1] -= 1
    return v


def bump(X, n=1):
    push(X, pop(X) + n if X else n - 1)


def seat(X, copies):
    """what a side looks like after the head has moved a block of groups 110 to it"""
    bump(X)
    push(X, 1, copies - 1)
    push(X, 0)


def move(mode, L, R):
    """`next` of lean/StackMap.lean; None: halt"""
    if mode == "A":
        bump(L)
        return "R"
    if mode in "BR" and not R:
        bump(L)
        return "C"
    if mode == "B":
        v = pop(R)
        bump(L)
        push(L, 0)
        if v >= 2:
            push(R, v - 2)
        return "B" if v == 1 else "R"
    if mode == "R":
        v = pop(R)
        if v == 0:
            bump(L)
            return "E"
        bump(L, 2)
        if v == 1:
            return "C"
        push(L, 0)
        if v >= 4:
            push(R, v - 4)
        return "B" if v == 3 else "R"
    if mode == "C":
        bump(R)
        if not L:
            return "A"
        v = pop(L)
        if v == 0:
            push(L, 0 if L else 2)
            return "R"
        if v == 1:
            push(R, 0)
            return "C"
        if v == 2:
            bump(L, 3)
        else:
            push(L, v - 3)
            push(L, 0)
        return "B"
    if not R:
        return None
    v = pop(R)
    if v == 0:
        bump(L, 2)
        return "A"
    if v == 1:
        push(L, 1 if L else 3)
        return "C"
    push(L, 0 if L else 2)
    push(R, v - 2)
    return "B"


def passage(L, R):
    """the map on sizes; the name of the case, or None (nothing changed)"""
    if len(L) < 3 or not R or L[-1] != [2, 1] or L[-2][0] != 1 or R[-1][0] != 1:
        return None
    x, b = L[-2][1], R[-1][1]
    k, r = divmod(b, 4)
    if k < x:
        if len(R) < 2 or R[-2] != [2, 1] or r % 2 and (len(R) < 3 or R[-3][0] != 1):
            return None
        del R[-2:], L[-2:]
        if r % 2:
            pop(R)
        push(L, 1, x - k - 1)
        push(L, 2 if r > 1 else 5)
        push(L, 1, 5 * k + (0, 2, 3, 5)[r])
        push(L, 2)
        return "stop%d" % r
    m, copies = L[-3]
    left = b - 4 * x - 2 * (m // 3) - 6
    if copies != 1 or m % 3 != 2 or left < 0 or len(L) < 4:
        return None
    del L[-3:]
    R.pop()
    push(L, 2)
    push(R, 1, left)
    bump(R)
    push(R, 1, 5 * x + m + 5)
    return "pass"


def operation(mode, L, R):
    """(new mode, name); new mode None: halt"""
    if mode == "C":
        name = passage(L, R)
        if name:
            return "C", name
        if len(L) > 1 and L[-1][0] == 1 and L[-2] == [2, 1]:         # groups beside the head, then a marked group 1110
            a = L.pop()[1]
            if len(L) > 1 and L[-2][0] == 1:
                x = L[-2][1]
                k = x if not R else min(x, R[-1][1] // 4) if R[-1][0] == 1 else 0
                if k:
                    L.pop()
                    if L[-1][1] == k:
                        L.pop()
                    else:
                        L[-1][1] -= k
                    push(L, 2)
                    if not R:
                        push(L, 1, a + 3 * k)
                        return "C", "walk"
                    if R[-1][1] == 4 * k:
                        R.pop()
                    else:
                        R[-1][1] -= 4 * k
                    push(L, 1, a + 5 * k)
                    return "C", "eat"
            seat(R, a)
            return "C", "cross"
        if L and L[-1][0] == 1:
            seat(R, L.pop()[1])
            return "C", "cross"
    if mode == "B" and R and R[-1][0] == 1:
        seat(L, R.pop()[1])
        return "B", "cross"
    return move(mode, L, R), "move"


def numbers(X):
    return [v for v, copies in X for _ in range(copies)]


def runs(numbers_):
    X = []
    for v in numbers_:
        push(X, v)
    return X


def compare(mode, L, R, operations, moves):
    """each operation must be a stretch of single moves"""
    m, A, B = mode, runs(numbers(L)), runs(numbers(R))
    done = 0
    for _ in range(operations):
        mode, _ = operation(mode, L, R)
        while True:
            m = move(m, A, B)
            done += 1
            assert done < 3 * 10 ** 6
            if m is None or (m, A, B) == (mode, runs(numbers(L)), runs(numbers(R))):
                break
        assert m == mode
        if mode is None or done > moves:
            return


def check():
    compare("B", [[0, 1]], [], 10 ** 9, 10 ** 5)
    rng = random.Random(1)
    for _ in range(1500):
        side = lambda: runs([v for _ in range(rng.randrange(1, 5)) for v in [rng.choice((0, 2, 2, 5))] + [1] * rng.randrange(1, 30)])
        compare("C", side() + [[2, 1]], side(), 12, 10 ** 5)
    print("the map on sizes agrees with single moves, from blank tape and from 1,500 random pairs of lists")


def run(seconds):
    mode, L, R, stop = "B", [[0, 1]], [], time.time() + seconds
    cases, count, last, close = collections.Counter(), 0, 0, []
    while time.time() < stop:
        count += 1
        if mode == "C" and len(L) > 2 and L[-1] == [2, 1] and L[-2][0] == 1 and R and R[-1][0] == 1 and (
                len(R) == 1 or len(R) == 2 and R[0] == [0, 1]):
            last += 1
            if R[-1][1] >= 4 * L[-2][1]:
                close.append((R[-1][1] - 4 * L[-2][1], L[-2][1]))
        mode, name = operation(mode, L, R)
        cases[name] += 1
        if mode is None:
            print("halt")
            return
    largest = max(copies for X in (L, R) for _, copies in X)
    print("%d operations, blocks of up to 2^%d groups:" % (count, largest.bit_length()), dict(cases.most_common()))
    print("the last block was in use %d times, %d times with b >= 4x; smallest b - 4x (and x): %s" % (
        last, len(close), ", ".join("%d (%d)" % c for c in sorted(close)[:8])))


if __name__ == "__main__":
    if sys.argv[1:] == ["check"]:
        check()
    elif len(sys.argv) == 3 and sys.argv[1] == "run":
        run(float(sys.argv[2]))
    else:
        sys.exit(__doc__)
