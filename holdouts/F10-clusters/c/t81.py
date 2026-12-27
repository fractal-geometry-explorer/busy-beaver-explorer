"""Token model for the T81 pair (1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE and its partner).

Tape at an E-at-left-edge time: '0' followed by tokens a=10, x=1000, |=100, e=1 (last 1), gK = 1 0^K.
A configuration is a tuple of (token, count) runs.  oracle() runs the C oracle (oracle.c) on a batch.
"""
import os, subprocess, collections

M40 = '1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE'
ORACLE = os.environ.get('T81_ORACLE', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'oracle'))  # gcc -O2 -o oracle oracle.c
TOK = {1: 'a', 3: 'x', 2: '|', -1: 'e'}
CODE = {'a': '10', 'x': '1000', '|': '100', 'e': '1'}
CODE.update({f'g{k}': '1' + '0' * k for k in range(0, 12)})


def merge(C):
    M = []
    for t, c in C:
        if c == 0:
            continue
        if M and M[-1][0] == t:
            M[-1] = (t, M[-1][1] + c)
        else:
            M.append((t, c))
    return tuple(M)


def enc(C):
    return '0' + ''.join(CODE[t] * c for t, c in C)


def dec(s):
    i = s.index('1')
    z = i
    toks = []
    while i < len(s):
        j = i + 1
        while j < len(s) and s[j] == '0':
            j += 1
        g = j - i - 1 if j < len(s) else -1
        toks.append(TOK.get(g, f'g{g}'))
        i = j
    return z, merge([(t, 1) for t in toks])


def line2cfg(line):
    toks = line.split('|', 1)[1].split()
    out = []
    for tk in toks[1:]:
        g, c = tk.split('^')
        out.append((TOK.get(int(g), 'g' + g), int(c)))
    return merge(out)


def load_trace(fn):
    return [(int(l.split()[0]), line2cfg(l)) for l in open(fn) if '|' in l and ' z1 ' in l]


def oracle(batch, machine=M40, state='E', maxs=1e9):
    inp = ''.join(f'{machine} {state} {maxs:.0f} {enc(C)}\n' for C in batch)
    out = subprocess.run([ORACLE], input=inp, capture_output=True, text=True).stdout.split('\n')
    res = []
    for line in out[:len(batch)]:
        if line.startswith(('HALT', 'LIMIT', 'OOB')):
            res.append((line, None, None))
        else:
            t, s = line.split()
            z, C = dec(s)
            res.append((int(t), z, C))
    return res


def fmt(C):
    import re
    s = ' '.join(f'{t}{c if c > 1 else ""}' for t, c in C)
    return re.sub(r'(a3 \| )+', lambda m: f'[y{m.group(0).count("|")}] ', s)
