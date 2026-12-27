#!/usr/bin/env python3
"""The code of the tape and the rule for one round (27 December 2026), as proved in lean/Code.lean.

Every group p.q other than p.1 is one letter, p + q - 1 mod 3: W, w (2.3) or P (3.3). A group p.1 adds p + 1 to the next letter
towards the head. A digit alone looks like a W. Passes do not change this code, and one round turns the old tape T into
tau(T), read letter by letter by a machine with six states. Only the places of the digits are not in the code.

    python3 tape_code.py check       # tau against full rounds: 600 random old tapes, and both real starts for 16 rounds
    python3 tape_code.py far S N     # start S (A or E): the first 150 letters of N rounds, digits marked, words cut to 150 tokens
    python3 tape_code.py places      # places of the digits against the size beyond them, both real starts
"""
import random, re, sys
from epoch_jump import Old, after_overflow, epoch, push, used_up, word
from race_cert import START
from read_graph import cut, size

TOK = {'W': (2, 2), 'a': (2, 5), 'd': (4, 3), 'w': (2, 3), 'f': (3, 5), 'g': (2, 6), 'P': (3, 3), 'F': (3, 6)}
NAME = {v: k for k, v in TOK.items()}


def code(gs, n):
    """The first n letters, farthest first, of groups nearest first (p, q, count) with a far group 1.q."""
    out = []; add = 0
    for p, q, m in gs[-2::-1]:
        if q == 1:
            add += (p + 1) * m
        else:
            out.append('WwP'[(p + q - 1 + add) % 3]); add = 0
            out += ['WwP'[(p + q - 1) % 3]] * min(m - 1, n)
        if len(out) >= n:
            break
    return ''.join(out[:n])


def tau(T):
    """What one round makes of the tokens T, farthest first. r: the next letter; o: a W or a only raises it."""
    out = ''; r, o = 0, 1
    for t in T:
        p, q = TOK[t]
        if t in 'Wa':
            if o:
                r = (r + 1) % 3
            else:
                out += 'WwP'[r - 1]; r = 1
            o = t == 'a'
        else:
            out += 'WwP'[r]; r = (p + q - 1) % 3; o = t != 'P'
    return out


def groups(T):
    gs = []
    for t in reversed(T):
        push(gs, TOK[t] + (1,))
    push(gs, (1, 4, 1))
    return gs


def tokens(gs, n):
    """The first n tokens of a word, farthest first."""
    out = []
    for p, q, m in gs[-2::-1]:
        out += [NAME.get((p, q), '?')] * min(m, n - len(out))
    return ''.join(out)


def round_(gs):
    gs, y = after_overflow(gs, Old([], [])); _, gs, y = epoch(gs, y)
    return gs, used_up(y)


def check():
    rnd = random.Random(30); n = bad = 0
    for _ in range(600):
        T = ''.join(rnd.choice(rnd.choice(['WWWadwfgPF', 'WWWWWwa', 'wwPfgW'])) for _ in range(rnd.randint(3, 25))) + 'WW'
        gs, used = round_(groups(T))
        if used:
            t = tau(T); n += 1; bad += code(gs, len(t)) != t
    print('random old tapes: %d rounds, %d with another code than tau' % (n, bad))
    for s in 'AE':
        gs = word(START[s][1]); real = letters = 0
        for e in range(16):
            T = tokens(gs, 3000); new, used = round_(gs)
            t = tau(T[:T.index('?')] if '?' in T else T); real += code(new, len(t)) != t; letters += len(t); gs = cut(new, 100)
        print('start %s: 16 rounds, words cut to 100 tokens, %d letters compared, %d rounds differ' % (s, letters, real)); bad += real
    return bad == 0


def far(s, n):
    gs = word(START[s][1])
    for e in range(1, n + 1):
        gs, _ = round_(gs); T = tokens(gs, 150)
        print(e, re.sub(r'W+', lambda m: '[%d]' % len(m[0]), re.sub(r'w{3,}', lambda m: 'w%d' % len(m[0]), T))); gs = cut(gs, 150)
    return True


def places():
    for s in 'AE':
        gs = word(START[s][1]); lo, hi = 9, 0
        for e in range(18):
            gs, _ = round_(gs); S = x = 0
            for p, q, m in gs[-2::-1]:
                digits = (p + 1 if q == 1 else p + q - 4) // 3
                for _ in range(min(m, 3) if digits else 0):
                    r = (x + 1) / 2 ** S; lo = min(lo, r); hi = max(hi, r); S += size((p, q)); x += 1
                if not digits:
                    S += size((p, q)) * m; x += m
            gs = cut(gs, 100)
        print('start %s, 18 rounds: place of a digit from %.3f to %.3f times 2^(size beyond it)' % (s, lo, hi))
    return True


if __name__ == '__main__':
    a = sys.argv[1:] or ['check']
    good = far(a[1], int(a[2])) if a[0] == 'far' else places() if a[0] == 'places' else check()
    print('OK' if good else 'FAILED'); sys.exit(0 if good else 1)
