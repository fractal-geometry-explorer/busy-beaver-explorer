#!/usr/bin/env python3
"""Screens on DeepMind PR 61 word-run reductions, using the extracted stepMacro as an oracle.

  orbit   : run the blank-tape orbit N macro steps; sizes, growth, modes, halt
  cycles  : N1 translated-cycle screen on the orbit (same token shape, constant count delta)
  fuzz    : perturb one frame count of sampled orbit states, run each perturbed state up to M steps;
            halting rate tells whether the halt is reachable near the orbit (no robust shield)
  doors   : enumerate small configurations (top frames) and list those whose next step halts
"""
import subprocess, sys, os, random, json, time, re, collections

BIN = os.environ.get('WRBIN', '/tmp/wr/out')


def parse(st):
    m, rl, rr, L, R = st.split(';')
    fr = lambda s: [(a, int(b)) for a, b in (x.rsplit(':', 1) for x in s.split(','))] if s else []
    nat = lambda s: [int(x) for x in s.split(',')] if s else []
    return (m, tuple(nat(rl)), tuple(nat(rr)), tuple(fr(L)), tuple(fr(R)))


def show(s):
    m, rl, rr, L, R = s
    f = lambda xs: ','.join('%s:%d' % (t, d) for t, d in xs)
    return '%s;%s;%s;%s;%s' % (m, ','.join(map(str, rl)), ','.join(map(str, rr)), f(L), f(R))


class Oracle:
    def __init__(self, machine):
        self.name = machine
        self.p = subprocess.Popen([os.path.join(BIN, 'M_' + machine.replace('---', 'HHH') + '.bin')],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)

    def cmd(self, line):
        self.p.stdin.write(line + '\n'); self.p.stdin.flush()
        return self.p.stdout.readline().rstrip('\n')

    def s0(self):
        return parse(self.cmd('I'))

    def step(self, s):
        r = self.cmd('S ' + show(s))
        if r == 'HALT': return None
        if r == 'PARSE': raise ValueError(show(s))
        return parse(r)

    def run(self, s, n, k):
        """yields (i, state) every k steps; final ('END'|'HALT', i, state)"""
        self.p.stdin.write('T %d %d %s\n' % (n, k, show(s))); self.p.stdin.flush()
        out = []
        while True:
            l = self.p.stdout.readline().rstrip('\n')
            if l == 'DONE': break
            if l == 'PARSE': raise ValueError(show(s))
            a, b = l.split(':', 1)
            if a.startswith('END@') or a.startswith('HALT@'):
                tag, i = a.split('@'); out.append((tag, int(i), parse(b)))
            else:
                out.append((int(a), parse(b)))
        return out

    def close(self):
        self.p.kill()


def bits(s):
    # proxy for size: number of frames and log of counts
    m, rl, rr, L, R = s
    return len(L) + len(R), sum(d.bit_length() for _, d in L + R) + sum(x.bit_length() for x in rl + rr)


def orbit(machine, N, K, tlimit):
    o = Oracle(machine); s = o.s0(); i = 0; t0 = time.time(); samples = []
    halted = None
    while i < N and time.time() - t0 < tlimit:
        chunk = min(K * 100, N - i)
        out = o.run(s, chunk, K)
        for x in out:
            if isinstance(x[0], int):
                samples.append((i + x[0], bits(x[1]), x[1][0]))
        tag, j, s = out[-1]
        i += j
        if tag == 'HALT': halted = i; break
    o.close()
    return dict(machine=machine, steps=i, halted=halted, seconds=round(time.time() - t0, 1),
                frames=bits(s)[0], countbits=bits(s)[1], maxcount=max([d for _, d in s[3] + s[4]] + list(s[1] + s[2]) + [0]),
                samples=samples[::max(1, len(samples) // 40)], final=show(s)[:400])


def shape(s):
    m, rl, rr, L, R = s
    return (m, len(rl), len(rr), tuple(t for t, _ in L), tuple(t for t, _ in R))


def counts(s):
    m, rl, rr, L, R = s
    return tuple(rl) + tuple(rr) + tuple(d for _, d in L) + tuple(d for _, d in R)


def cycles(machine, N):
    """Look for i < j < l with shape equal and counts(j)-counts(i) == counts(l)-counts(j) != 0 and the
    intermediate count sequences shifted; check further periods by the oracle."""
    o = Oracle(machine); s = o.s0()
    out = o.run(s, N, 1)
    traj = [s] + [x[1] for x in out if isinstance(x[0], int)]
    byshape = collections.defaultdict(list)
    found = []
    for idx, st in enumerate(traj):
        sh = shape(st)
        lst = byshape[sh]
        c = counts(st)
        for jdx in lst[-30:]:
            d = tuple(a - b for a, b in zip(c, counts(traj[jdx])))
            if not any(d): continue
            p = idx - jdx
            nxt = idx + p
            if nxt < len(traj) and shape(traj[nxt]) == sh and tuple(a - b for a, b in zip(counts(traj[nxt]), c)) == d:
                found.append((jdx, p, d)); break
        lst.append(idx)
        if found: break
    res = dict(machine=machine, horizon=len(traj) - 1, candidate=None)
    if found:
        jdx, p, d = found[0]
        # test k more periods by oracle, extrapolating the count vector
        st = traj[jdx]; ok = 0
        for k in range(2, 12):
            m_, rl, rr, L, R = st
            c = [a + k * b for a, b in zip(counts(st), d)]
            if min(c) < 0: break
            ok += 1
        res['candidate'] = dict(start=jdx, period=p, delta=d)
    o.close()
    return res


def fuzz(machine, samples, M, seed=1, span=4):
    o = Oracle(machine); s = o.s0(); rnd = random.Random(seed)
    out = o.run(s, 200000, 1)
    traj = [x[1] for x in out if isinstance(x[0], int)]
    halts = []; tried = 0; invalid = 0
    for _ in range(samples):
        st = rnd.choice(traj)
        m, rl, rr, L, R = st
        sides = [('L', i) for i in range(min(len(L), 3))] + [('R', i) for i in range(min(len(R), 3))]
        if not sides: continue
        side, i = rnd.choice(sides)
        arr = list(L if side == 'L' else R)
        t, d = arr[i]
        nd = max(0, d + rnd.choice([x for x in range(-span, span + 1) if x != 0]))
        if nd == d: continue
        arr[i] = (t, nd)
        st2 = (m, rl, rr, tuple(arr), R) if side == 'L' else (m, rl, rr, L, tuple(arr))
        tried += 1
        r = o.run(st2, M, M)
        tag, j, _ = r[-1]
        if tag == 'HALT':
            halts.append(j)
    o.close()
    halts.sort()
    return dict(machine=machine, tried=tried, halted=len(halts), median_steps=halts[len(halts) // 2] if halts else None,
                min_steps=halts[0] if halts else None)


def doors(machine, depth=2, cmax=3):
    """Halt doors: for every mode and every pair of top frames (depth<=2 per side, counts<=cmax), does stepMacro
    return none? Returned as a census; the orbit's top contexts are compared with it."""
    o = Oracle(machine)
    info = open(os.path.join(BIN, 'M_' + machine.replace('---', 'HHH') + '.info')).read()
    d = eval(info.strip().split('\n')[-1])
    modes, tl, tr = d['modes'], d['tl'], d['tr']
    nl, nr = d['nl'], d['nr']
    def stacks(toks):
        res = [()]
        for t in toks:
            for c in range(cmax + 1):
                res.append(((t, c),))
        for t in toks:
            for u in toks:
                for c in range(cmax + 1):
                    for e in range(cmax + 1):
                        res.append(((t, c), (u, e)))
        return res
    SL, SR = stacks(tl), stacks(tr)
    halt = []; total = 0; err = 0
    for m in modes:
        for L in SL:
            for R in SR:
                st = (m, tuple([1] * nl), tuple([1] * nr), L, R)
                total += 1
                try:
                    r = o.step(st)
                except Exception:
                    err += 1; continue
                if r is None: halt.append(show(st))
    o.close()
    return dict(machine=machine, enumerated=total, halting=len(halt), examples=halt[:12])


if __name__ == '__main__':
    what = sys.argv[1]; ms = sys.argv[2:]
    for mc in ms:
        if what == 'orbit': r = orbit(mc, int(float(os.environ.get('N', '1e7'))), 1000, float(os.environ.get('TL', '300')))
        elif what == 'cycles': r = cycles(mc, int(float(os.environ.get('N', '2e5'))))
        elif what == 'fuzz': r = fuzz(mc, int(os.environ.get('S', '400')), int(float(os.environ.get('M', '2e4'))))
        elif what == 'doors': r = doors(mc)
        print(json.dumps(r), flush=True)


def vcheck(o, s):
    r = o.cmd('V ' + show(s))
    if r not in ('T', 'F'): raise ValueError(r)
    return r == 'T'


def doorsV(machine, nstates=200000, nper=40, seed=7, span=4):
    """Perturb counts/tokens of orbit states, keep the perturbed states that satisfy DeepMind's ValidState,
    and record which of those halt at the next macro step (genuine halting configurations)."""
    o = Oracle(machine); rnd = random.Random(seed)
    info = eval(open(os.path.join(BIN, 'M_' + machine.replace('---', 'HHH') + '.info')).read().strip().split('\n')[-1])
    tl, tr = info['tl'], info['tr']
    out = o.run(o.s0(), nstates, max(1, nstates // 2000))
    traj = [x[1] for x in out if isinstance(x[0], int)]
    bad_orbit = sum(1 for s in traj[:300] if not vcheck(o, s))
    tried = valid = 0; halting = []; seen = set()
    for s in traj:
        for _ in range(nper):
            m, rl, rr, L, R = s
            L = list(L); R = list(R)
            for _k in range(rnd.choice([1, 1, 2])):
                side = rnd.choice('LR')
                arr, toks = (L, tl) if side == 'L' else (R, tr)
                if not arr: continue
                i = min(int(rnd.expovariate(0.7)), len(arr) - 1)
                t, d = arr[i]
                if rnd.random() < 0.25:
                    arr[i] = (rnd.choice(toks), d)
                else:
                    arr[i] = (t, max(0, d + rnd.choice([x for x in range(-span, span + 1) if x])))
            st = (m, rl, rr, tuple(L), tuple(R))
            if st in seen: continue
            seen.add(st); tried += 1
            if not vcheck(o, st): continue
            valid += 1
            if o.step(st) is None:
                halting.append(show(st))
    o.close()
    return dict(machine=machine, orbit_states_invalid=bad_orbit, perturbed=tried, valid=valid,
                halting=len(halting), examples=sorted(halting, key=len)[:6])
