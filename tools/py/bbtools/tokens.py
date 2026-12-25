"""The two-word sweepers on whole digits and separators: the program of tools/lean/TM/FrontRun.lean.

A word is a list of the digits 0, 1, 2 (cells 010, 110, 100) and separators S (1010).  A state is (mode, n, rest): `n`
visits still to be made to `rest`, which is in step (W) or behind an extra 0 (Z), 1 (O) or 10 (F, the front of a round).
A digit divides n by 3, a separator doubles it.  The program stops (`Stop`) where the machine may leave cells out of step:
at a digit 1 with no visits left behind an extra 1 or 10, and at a digit 0 or 1 with none left behind an extra 0.

usage: python3 -m bbtools.tokens check [MACHINE]       against bbtools.push: 5,000 random words each, stops included
       python3 -m bbtools.tokens run MACHINE ROUNDS    1500 rounds: about half a minute
"""
import random
import sys

from bbtools import push

S = '|'
CELLS = {0: '010', 1: '110', 2: '100', S: '1010'}


class Stop(Exception):
    pass


def add(word, n):
    """A word after n visits."""
    word, i = list(word), 0
    while n:
        if i == len(word):
            word.append(2)
            n -= 1
        if word[i] == S:
            n *= 2
        else:
            n, word[i] = divmod(n + word[i], 3)
        i += 1
    return word


def through(m, u):
    """0LC: a run through the word from state F that turns back at a digit 0."""
    out = []
    for i, t in enumerate(u):
        rest = u[i + 1:]
        if t == 0:
            return out + [S], ('W', 2 * m, rest)
        out.append(m % 3)
        if t != 1:
            return out, ('Z' if t == 2 else 'F', m // 3 + 2, rest)
        m = m // 3 + 1
    return out, ('W', m, [2])


def through2(m, u):
    """0LA: the same, turning back at a digit 2."""
    out = []
    for i, t in enumerate(u):
        rest = u[i + 1:]
        if t == 2:
            return out + [S], ('W', 2 * m + 1, rest)
        out.append(m % 3)
        if t != 0:
            return out, ('Z', m // 3 + 1, rest) if t == 1 else ('F', m // 3 + 1, add(rest, 2))
        m //= 3
    return out, ('W', m, [0, 2])


def rule_c(s, end):
    def one(n, u):
        if not u:
            return [S], ('W', 2 * n, end)
        if u[0] in (0, 1):
            return [S, S], ('W', 4 * n + s * (u[0] == 0), u[1:])
        return [S, (2 * n + 2) % 3], ('Z' if u[0] == 2 else 'F', (2 * n + 2) // 3, u[1:])
    return one


def rule_d(s, end):
    def one(n, u):
        if not u:
            return [S], ('W', 2 * n, end)
        if u[0] in (0, 1):
            return [S, S], ('W', 4 * n + 2 + s * (u[0] == 0), u[1:])
        return [S, 2 * n % 3], ('O', 2 * n // 3, u[1:]) if u[0] == 2 else ('F', 2 * n // 3 + 1, u[1:])
    return one


def rule_e(n, u):
    if not u:
        return [S], ('W', 2 * n, [1])
    if u[0] == 0:
        return [S], ('O', 2 * n, [1] + u[1:])
    if u[0] == 2:
        return [S, S], ('W', 4 * n + 1, u[1:])
    return [S, (2 * n + 1) % 3], ('Z', (2 * n + 1) // 3, u[1:]) if u[0] == 1 else ('F', (2 * n + 1) // 3, add(u[1:], 2))


def rule_f(n, u):
    out, s = through(2 * n + 1, u)
    return [S] + out, s


def rule_g(n, u):
    out, s = through2(2 * n + 1, u)
    return [S] + out, s


def rule_a(n, u):
    return [n % 3], ('F', 1 + n // 3, add(u, 1))


def rule_b(n, u):
    return [S], ('O', 2 * n + 1, u)


# what n + 1 visits do with the front at a digit 1, before the rest u: the tokens left behind, and the next state
ONE = {
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---': rule_e,
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---': rule_c(2, [1]),
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---': rule_g,
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---': rule_f,
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---': rule_d(1, [S, 1, 2]),
    '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---': rule_d(2, [1, 2]),
    '1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---': rule_a,
    '1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA': rule_b,
    '1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---': rule_c(1, [S, 2]),
    '1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA': rule_c(1, [S, 2]),
    '1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---': rule_a,
}


def step(one, mode, n, t, rest):
    """The tokens left behind and the next state, for the first token t of the rest (None: blank tape)."""
    if mode == 'W':
        if t == S:
            return [S], ('W', 2 * n, rest)
        r = 2 if t is None else t
        # blank tape becomes the digit 2 on the first visit
        n += r if t is not None else 1
        return [n % 3], ('W', n // 3, rest)
    if mode == 'Z':
        if n:
            return [], ('O', n - 1, rest if t is None else [t] + rest)
        if t in (0, 1):
            raise Stop
        return [0], ('Z' if t == 2 else 'F', 0, rest)
    if t is None:
        return [], ('W', n, [2])
    if t == 1 and n == 0:
        raise Stop
    if mode == 'O':
        if t in (0, 1):
            return [S], ('W', 2 * (n - t), rest)
        return [(n + 1) % 3], ('Z' if t == 2 else 'F', (n + 1) // 3, rest)
    if t == 0:
        return [(n + 2) % 3], ('F', (n + 2) // 3, rest)
    if t == 1:
        return one(n - 1, rest)
    return [S], ('Z' if t == 2 else 'F', 2 * n, rest)


def visits(name, word, n, mode='F'):
    """The word left by n visits to `word` behind the cells of `mode`, and the path: (tokens done, mode, n, next token)."""
    one, out, rest, path = ONE[name], [], list(word)[::-1], []
    while True:
        path.append((len(out), mode, n, rest[-1] if rest else None))
        if (mode == 'W' and n == 0) or (mode == 'Z' and n == 0 and not rest):
            return out + rest[::-1], path
        t = rest.pop() if rest else None
        if mode == 'F' and t == 1:      # the rules at a digit 1 want the whole rest
            if n == 0:
                raise Stop
            p, (mode, n, new) = one(n - 1, rest[::-1])
            rest = new[::-1]
        else:
            p, (mode, n, new) = step(one, mode, n, t, [])
            rest += new[::-1]
        out += p


def read(cells):
    """The tokens of a clean word."""
    out = []
    cells += '0000'
    while '1' in cells:
        t = next(t for t, c in CELLS.items() if cells.startswith(c))
        out.append(t)
        cells = cells[len(CELLS[t]):]
    return out


def cells(word):
    return ''.join(CELLS[t] for t in word).rstrip('0')


def rounds(name, k):
    """The paths of the first k rounds."""
    word = read(push.TABLES[name][3])
    for _ in range(k):
        word, path = visits(name, word, 1)
        yield path


def check(name, trials=5000):
    machine, rnd, stops = push.Machine(name), random.Random(1), 0
    for _ in range(trials):
        word = [rnd.choice((0, 0, 1, 2, 2, S)) for _ in range(rnd.randint(0, 9))]
        n = rnd.choice((1, 1, 1, 2, 3, 4, 5, 9))
        left, _ = machine.visits('10' + cells(word), n)
        try:
            new = visits(name, word, n)[0]
        except Stop:
            stops += 1
            assert not push.clean(left), (name, word, n, left)
        else:
            assert cells(new) == left, (name, word, n, new, left)
    print('%s: %d words agree, %d of them stop' % (name, trials, stops))


def run(name, k):
    """Run k rounds; how close do the visits come to running out in front of a digit?"""
    ends = []
    for path in rounds(name, k):
        # the last place where the word is still out of step: the visits left there
        ends.append([(at, n) for at, mode, n, _ in path if mode != 'W'][-1])
    for lo, hi in ((1, 10), (11, 100), (101, k)):
        if lo <= k:
            n = min(n for _, n in ends[lo - 1:hi])
            print('rounds %d to %d: at least %s visits left where the word is back in step' % (
                lo, min(hi, k), n if n < 1000 else '10^%d' % (len(str(n)) - 1)))
    print('round %d: back in step after %d tokens' % (k, ends[-1][0]))


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'check':
        for name in sys.argv[2:] or ONE:
            check(name)
    elif len(sys.argv) == 4 and sys.argv[1] == 'run':
        run(sys.argv[2], int(sys.argv[3]))
    else:
        sys.exit(__doc__)
