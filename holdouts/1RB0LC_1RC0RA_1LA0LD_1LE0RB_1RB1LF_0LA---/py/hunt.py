"""Exact block-list halt hunt for the R03 cursor-core machines (37843 frame).

usage: python3 hunt.py MACHINE TARGET_STEPS      (checkpoints in $LR_CKPT, log lines on stdout and in $LR_CKPT/log.txt)

Runs Sim4 (tok.py rounds on engine.Eng, jumps over walking cursors, cursor-free rounds and the `| 1` tail, each jump
checked on explicit rounds first) with the machine's E0 and start state.  Logs: every round start whose tape holds
1111 (with the window), every new cell word directly before a separator, every cursor-free tape (PURE), births.
"""
import os, sys, re, time, pickle
import engine
MACH = {
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---': ('1RB', 'A'),
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---': ('1LC', 'A'),
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---': ('1RD', 'A'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---': ('1RB', 'B'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---': ('1LC', 'B'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---': ('1RD', 'B'),
}
M = sys.argv[1]; TARGET = float(sys.argv[2])
e0, st0 = MACH[M]
engine.T[('E', 0)] = (1, 1 if e0[1] == 'R' else -1, e0[2])
from tok import norm, show
from sim4 import Sim4
from skip import Sim5
CK = os.environ.get('LR_CKPT', '.')
LINES = []
def log(x):
    print(x); sys.stdout.flush()
    if x.startswith('prog'):
        LINES[:] = [l for l in LINES if not l.startswith('prog')][-0:] + [l for l in LINES if l.startswith('prog')][-30:]
    if x.startswith('1111') and sum(1 for l in LINES if l.startswith('1111')) > 2000: return
    LINES.append(x)
ck = os.path.join(CK, 'state.pkl')
if os.path.exists(ck):
    d = pickle.load(open(ck, 'rb'))
    s = Sim5(); s.__dict__.update(d['sim']); seenw = d['seenw']; nb = d['nb']; n1111 = d['n1111']; prevq = d['prevq']
    LINES[:] = d.get('lines', [])
    log(f'RESUME r={s.rounds} steps={s.steps:.4e}')
else:
    e = engine.Eng(); e.st = st0
    assert e.run_event()
    s = Sim5(); s.compress(norm([([x[0]] if type(x) is list else x) for x in reversed(e.R)])); s.steps = e.steps; s.rounds = 1
    seenw = set(); nb = 0; n1111 = 0; prevq = True
    log(f'START {M} E0={e0} start={st0}: first event at step {e.steps}: {show(s.main, 200)}')
def save():
    tmp = ck + '.tmp'
    d = dict(sim={k: v for k, v in s.__dict__.items() if k != 'hist'}, seenw=seenw, nb=nb, n1111=n1111, prevq=prevq, lines=LINES)
    d['sim']['hist'] = []
    with open(tmp, 'wb') as f: pickle.dump(d, f)
    os.replace(tmp, ck)
    with open(os.path.join(CK, 'log.txt.tmp'), 'w') as f: f.write('\n'.join(LINES) + '\n')
    os.replace(os.path.join(CK, 'log.txt.tmp'), os.path.join(CK, 'log.txt'))
    import hashlib
    dig = hashlib.sha256(repr((s.main, s.K, s.steps)).encode()).hexdigest()[:16]
    with open(os.path.join(CK, 'PROGRESS.tmp'), 'w') as f:
        f.write(f'steps={s.steps:.4e} rounds={s.rounds} ntok={len(s.main)} K={s.K} 1111-rounds={n1111} digest={dig}\n')
    os.replace(os.path.join(CK, 'PROGRESS.tmp'), os.path.join(CK, 'PROGRESS'))
pat = re.compile(r'"[01]*1111|\d "111|^"0*111')
t0 = last = time.time(); lastsave = time.time(); lastfull = 0
while s.steps < TARGET and not s.halted:
    first_before = s.main[0] if s.main else None
    s.step_any()
    full = (s.rounds - lastfull) >= 2000
    if full:
        lastfull = s.rounds; sh = show(s.main)
    else:
        # only the part of the tape up to the first cursor and a margin can have changed in this round
        SP = [0, [1], 1, 0]; mm_ = s.main
        from skip import chain_len
        c0 = 1 + 5 * chain_len(mm_) if mm_ and type(mm_[0]) is list else 0
        ci = next((i for i in range(c0, len(mm_)) if type(mm_[i]) is not list and mm_[i:i + 4] != SP
                   and not (i >= 2 and mm_[i - 2:i + 2] == SP) and not (i >= 3 and mm_[i - 3:i + 1] == SP)), len(mm_))
        sh = show(s.main[:ci + 400])
    if sh.startswith('|') or sh.startswith('"'): nb += 1
    mm = pat.search(sh)
    if mm:
        n1111 += 1; i = mm.start()
        log('1111 r=%d steps=%d ctx=%s' % (s.rounds, s.steps, sh[max(0, i - 120):i + 80]))
    for mw in re.finditer(r'("[01]+") \|', sh):
        key = mw.group(1)
        if key not in seenw:
            seenw.add(key); j = mw.start()
            log('WORDSEP %s r=%d steps=%d ctx=%s' % (key, s.rounds, s.steps, sh[max(0, j - 120):j + 60]))
    q = '"' in sh
    if not q and prevq:
        log('PURE r=%d steps=%.4e K=%d %s' % (s.rounds, s.steps, s.K, sh[:300]))
    prevq = q
    now = time.time()
    if now - last > float(os.environ.get("PROG", 300)):
        last = now
        log('prog r=%d steps=%.4e t=%.0f ntok=%d K=%d tj=%d j=%d %s' % (s.rounds, s.steps, now - t0, len(s.main), s.K, s.tjumps, s.jumps, sh[:200]))
    if now - lastsave > 240:
        save(); lastsave = now
if s.halted:
    log(f'HALT at step {s.steps}, round {s.rounds}')
else:
    log(f'DONE no halt to step {s.steps:.6e}, round {s.rounds}; rounds with 1111: {n1111}; words before |: {sorted(seenw)}')
save()
sys.exit(0)
