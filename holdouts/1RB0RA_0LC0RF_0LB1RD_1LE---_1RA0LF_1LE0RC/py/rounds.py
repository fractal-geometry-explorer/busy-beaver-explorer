"""The countdown of the next rebuild, round after round, without hand work (24 December 2026).

py/countdown.py follows two rounds with a boundary and a block-side formula found by hand.  Here each round is
set up by one rule:

  * Boundary: run the machine itself for 2,000,000 steps from the exact tape at the end of the last round, then
    look where the plain binary words (11010 = 1, 10100 = 0) at the left of the tape end.  From 150 cells right of
    that place leftwards, take the first cell that the machine, over 30,000 returns, always crosses leftwards in
    state C and comes back over in a pattern of period 3, and for which the block side has a closed form:
    If there is none, the same from 300 cells right of that place, waiting longer for each cell and with periods
    up to 2,100 ticks on the block side.
  * Block side: a part next to the boundary that repeats every P ticks and, left of it, a binary number that
    grows by fixed amounts every P ticks.  P and the amounts are read off 2,400 (or 9,000) ticks and the formula is checked
    against direct ticks at 26 times up to 1,000,003.
  * Wall side: the low part is the longest run of first words with a period of at most 48 ticks; the rest is
    learned and followed as in countdown.py (class Follower), every carry that matters run with the machine.
  * The round ends when the head leaves the wall in another state than C.  Both sides are joined at that tick
    and the next round starts from the exact tape.

The number of untouched block words is a stand-in (really about 5.8*10^19); words are added on the left when the
binary number needs room.  Nothing here is proved; a halt would show as a halting tick or in the direct runs.

usage: python3 rounds.py [number of rounds, default 8]
       state is kept in $LR_CKPT (or the temp folder) as rounds_state.pkl, so a run can be continued;
       results so far are in rounds.json next to it
"""
import json
import os
import pickle
import random
import statistics
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import countdown as cd  # noqa: E402

sc = cd.sc
CKPT = os.environ.get('LR_CKPT') or tempfile.gettempdir()
START_STANDIN = 161           # stand-in block words at the start of the rebuild (the real count is 36 mod 125 too)


def advance(tape, h, st, steps):
    r, full, s, _, _, h2, st2 = cd.run_cross(tape, h, st, 0, 10 ** 15, maxsteps=int(steps))
    return r, full, h2, 'ABCDEF'[st2], s


def leadbits(tape):
    q = 0
    while tape[1 + 5 * q:6 + 5 * q] in cd.BIT:
        q += 1
    return q


def untouched(tape):
    q = 0
    while tape[1 + 5 * q:6 + 5 * q] == '10100':
        q += 1
    return q


def find_boundary(tape, h, st):
    r, tape, h, st, s = advance(tape, h, st, 2e6)
    if r == -1:
        return ('halt', s)
    qs, t2, h2, s2 = [], tape, h, st
    for i in range(9):
        r, t2, h2, s2, s = advance(t2, h2, s2, 300001)
        if r == -1:
            return ('halt', 2000000 + 300001 * i + s)
        qs.append(leadbits(t2))
    q, K = int(statistics.median(qs)), 30000
    # a good boundary is mostly crossed about every 100 steps; if there is none, look further, wait longer and
    # allow longer periods on the block side
    for wide in (False, True):
        for Y in range(5 * q + 150, 5 * q - 20, -1) if not wide else range(5 * q + 300, 5 * q - 100, -1):
            if wide:                                      # a quick look first
                r, full, steps, ent, ext, h3, st3 = cd.run_cross(tape, h, st, Y, 1000, maxsteps=10 ** 7, cap=1005)
                if len(ext) < 100 or ext[-60:] != 'C' * 60 or ent[-57:] != ent[-60:-3]:
                    continue
            r, full, steps, ent, ext, h3, st3 = cd.run_cross(tape, h, st, Y, K, maxsteps=10 ** 9 if wide else 10 ** 7, cap=K + 5)
            if r == -1:
                return ('halt', 2000000 + steps)
            e = ent[-20001:]
            if r == 2 and len(ext) == K and ext[-20000:] == 'C' * 20000 and e[3:] == e[:-3]:
                try:
                    L = Left(full[:Y], ent[-3:], wide)
                except RuntimeError:
                    continue
                if L.check():
                    return ('ok', Y, full, ent[-3:], L)
    return ('no boundary', qs)


def split(x):
    q = leadbits(x)
    return ''.join(cd.BIT[x[1 + 5 * i:6 + 5 * i]] for i in range(q)), x[1 + 5 * q:]


class Left:
    """Block side: direct ticks for the first few, then a binary number that grows by c[phase] every P ticks."""

    def __init__(s, left, d, wide=False):
        s.left0, s.d, s.wide, xs, x = left, d, wide, [left], left
        for T in range(1, 9000 if wide else 2400):
            r, b, x = cd.block_ticks(x, 1, T - 1, d)
            if r:
                raise RuntimeError(f'the block side leaves its pattern at tick {T}')
            xs.append(x)
        sp = [split(x) for x in xs]

        def df(T, P):
            return int(sp[T + P][0], 2) - int(sp[T][0], 2)
        for T0 in (0, 72, 144, 288, 576):
            for P in range(3, 2100, 3) if wide else (3, 6, 12, 24, 48, 72, 144, 288):
                if T0 + 4 * P < len(xs) and sp[T0 + P][1] == sp[T0][1] and all(sp[T + P][1] == sp[T][1] and df(T, P) == df(T + P, P) == df(T + 2 * P, P)
                                                 for T in range(T0, T0 + P)):
                    s.T0, s.P, s.c = T0, P, [df(T0 + i, P) for i in range(P)]
                    return
        raise RuntimeError('no closed form for the block side')

    def direct(s, T):
        r, b, x = cd.block_ticks(s.left0, T, 0, s.d)
        assert r == 0
        return x

    def at(s, T):
        if T < s.T0 + s.P:
            return s.direct(T)
        q, rm = divmod(T - s.T0, s.P)
        bits, tail = split(s.direct(s.T0 + rm))
        nb = bin(int(bits, 2) + s.c[rm] * q)[2:]
        if len(nb) > len(bits) - 3:
            raise OverflowError
        return '0' + ''.join(cd.WORD[c] for c in nb.zfill(len(bits))) + tail

    def check(s):
        rng, x, t, ok = random.Random(2), s.left0, 0, True
        for T in sorted(rng.sample(range(s.T0 + s.P, 300000), 25)) + [1000003]:
            r, b, x = cd.block_ticks(x, T - t, t, s.d)
            t = T
            ok &= r == 0 and s.at(T) == x
        return ok


def setup_wall(R, d):
    settle = 576
    for attempt in range(4):
        r, b, w0 = cd.wall_ticks(R, settle, d)
        if r:
            return ('early', r - 1, b)
        hist, x = [w0], w0
        for k in range(1536):
            r, b, x = cd.wall_ticks(x, 1, d[k % 3:] + d[:k % 3])
            if r:
                return ('early', settle + k, b)
            hist.append(x)
        t, _ = sc.toks(w0)
        for EM in range(min(80, len(t) - 8), 0, -1):
            L = sum(len(a) for a in t[:EM])
            for NT in (3, 6, 12, 24, 48):
                if all(hist[i][:L] == hist[i + NT][:L] for i in range(len(hist) - NT)):
                    return ('ok', settle, w0, EM, NT)
        settle *= 4
    return ('no low part',)


def one_round(tape, h, st, log):
    if untouched(tape) < 150 and tape[1:6] != '01101':   # room for the binary number (not before the block is rewritten)
        tape, h = '0' + '10100' * 200 + tape[1:], h + 1000
    fb = find_boundary(tape, h, st)
    if fb[0] != 'ok':
        return ('stop', fb)
    _, Y, full, d, L = fb
    log(f'  boundary found {len(full) - Y} cells from the right end, returns {d}')
    left, R = full[:Y], full[Y:]
    sw = setup_wall(R, d)
    if sw[0] == 'early':                       # the round is over within the first ticks: join there
        Tr, bad = sw[1], sw[2]
        r, b, x = cd.wall_ticks(R, Tr, d)
        assert r == 0
        n, EM, NT = 0, 0, 0
    elif sw[0] != 'ok':
        return ('stop', sw)
    else:
        _, settle, w0, EM, NT = sw
        F = cd.Follower(w0, cd.oracle_for(d, NT), EM)
        F.run(seconds=min(2400, max(60, float(os.environ.get('LR_DEADLINE', time.time() + 1e6)) - time.time() - 600)))
        n, w, y = F.end
        Tr, bad = settle + NT * (n - 1) + y[1], y[0]
        r, b, x = cd.wall_ticks(w, y[1], d)
        assert r == 0
    extra = 0
    while True:
        try:
            lf = L.at(Tr + 1)
            break
        except OverflowError:
            extra += 200
            L = Left('0' + '10100' * extra + left[1:], d, L.wide)
    info = dict(boundary_from_right=len(full) - Y, wall_cells=len(x), returns=d, block_period=L.P, block_step=max(L.c),
                low_words=EM, ticks_per_carry=NT, carries=n, wall_tick=Tr, wall_tick_bits=Tr.bit_length(),
                exit={None: 'pause', -1: 'HALT', -2: 'very long visit', -3: 'out of room'}.get(bad) or 'ABCDEF'[bad],
                words_in_use=(len(lf) - 1) // 5 - untouched(lf))
    log(f"  boundary {info['boundary_from_right']} cells from the right end, returns {d}; block side + {max(L.c)} every "
        f"{L.P} ticks (checked); wall low part {EM} words, {NT} ticks per carry")
    log(f"  {'paused' if bad is None else 'ends'} at wall tick {Tr:,} ({Tr.bit_length()} bits): "
        f"{'joined again there to continue' if bad is None else 'the head leaves the wall with ' + info['exit']}; "
        f"wall {len(x)} cells; block words in use {info['words_in_use']}")
    if bad is not None and bad < 0:
        return ('stop', (info['exit'], info), lf + x, len(lf), d[Tr % 3])
    return ('next', (lf + x, len(lf), d[Tr % 3]), info)


def nrounds(rounds):
    """Finished rounds; a long round is followed in pieces, each ending in a pause except the last."""
    return sum(r.get('exit') != 'pause' for r in rounds)


def save(state, rounds, done):
    for name, data, mode in (('rounds_state.pkl', pickle.dumps((state, rounds, done)), 'wb'),
                             ('rounds.json', json.dumps(dict(done=done, rounds=rounds), indent=1), 'w'),
                             ('PROGRESS', f'{nrounds(rounds)} rounds, {len(rounds) - nrounds(rounds)} pauses; {done or "running"}\n', 'w')):
        p = os.path.join(CKPT, name)
        with open(p + '.tmp', mode) as f:
            f.write(data)
        os.replace(p + '.tmp', p)


def main():
    want = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    p = os.path.join(CKPT, 'rounds_state.pkl')
    if os.path.exists(p):
        state, rounds, done = pickle.load(open(p, 'rb'))
        print(f'continuing after round {nrounds(rounds)}')
        if 'no boundary' in done:                 # the search may have been widened since
            done = ''
    else:
        import contextlib
        import io
        with contextlib.redirect_stdout(io.StringIO()):
            _, _, W = sc.main()
        state, rounds, done = ('0' + '01101' * START_STANDIN + W, 0, 'C'), [], ''
    while not done and nrounds(rounds) < want:
        T0 = time.time()
        print(f'--- round {nrounds(rounds) + 1}', flush=True)
        res = one_round(*state, log=lambda m: print(m, flush=True))
        if res[0] == 'stop':
            done = str(res[1])[:2000]
            print('STOP:', done[:400], flush=True)
        else:
            state = res[1]
            rounds.append(res[2])
            print(f'  [{round(time.time() - T0)} s]', flush=True)
        save(state, rounds, done)
    if not done:
        r, full, h, st, s = advance(*state, 10 ** 9)
        print(f'after round {nrounds(rounds)}: the machine run on for 10^9 steps:', 'HALT' if r == -1 else 'no halt')
    return 0 if done or nrounds(rounds) >= want else 1


if __name__ == '__main__':
    sys.exit(main())
