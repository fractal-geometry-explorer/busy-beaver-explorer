"""One unbroken run over billions of levels: c/levels in chunks, in parallel, joined up, and its skipped levels redone exactly with levels.py.

usage: python3 levels_far.py K [WORKERS=4]     from level 1001 to level 2^K (K = 31: 15 minutes on 4 cores)

A chunk starts from the normal start of its first level.  The run itself may have another start there, so two chunks are joined at a level
where both have the normal start.  A skipped level is handled in the same way: c/levels goes on from the next normal start.
"""
import os, subprocess, sys, tempfile
from multiprocessing import Pool
from levels import Halt, level, normal

HERE = os.path.dirname(os.path.abspath(__file__))


def chunks(K):
    yield 1001, 2**20 - 61
    for k in range(20, K):                       # normal starts are short between 1.5 * 2^k and 2^(k+1) - 60
        a, b = 2**k - 61, 2**k * 3 // 2 + 101
        n = max(1, 2**(k - 25)) if k > 25 else 1
        cut = [a] + [a + (b - a) * j // n | 1 for j in range(1, n + 1)]
        yield from zip(cut, cut[1:])


def work(job):
    program, a, b = job
    return a, subprocess.run([program, 'run', str(a), str(b)], capture_output=True, text=True, check=True).stdout.split('\n')


def meet(run, fast):
    """follow the run and the fast program from two (level, start) until they agree"""
    n = 0
    while run != fast or run[1] != normal(run[0] - 1):
        if run[0] <= fast[0]: run = level(*run)[:2]
        else: fast = level(*fast)[:2]
        n += 1
        assert n < 1000, 'no meeting'
    return run[0]


def redo(z):
    """the exact run from the start of a skipped level, until it agrees with the fast program"""
    I, s = z
    try: J, t, _, _ = level(I, s)
    except Halt as e: return 'HALT', e.args
    return 'ok', meet((J, t), (I + 2, normal(I + 1)))


if __name__ == '__main__':
    K = int(sys.argv[1]); workers = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    program = os.path.join(tempfile.mkdtemp(), 'levels')
    subprocess.run(['g++', '-O3', '-march=native', '-fwrapv', '-o', program, os.path.join(HERE, '..', 'c', 'levels.cpp')], check=True)
    skipped, end, total, joined = [], None, 0, 0
    with Pool(workers) as p:
        for a, lines in p.imap(work, [(program, a, b) for a, b in chunks(K)]):
            normal_at = {int(l[2:]) for l in lines if l.startswith('n ')}
            skipped += [tuple(map(int, l.split()[1:])) for l in lines if l.startswith('skip')]
            for l in lines:
                if l and l[0] not in 'ns#': print(l)                      # HALT, or a level that was jumped over
            words = [l for l in lines if l.startswith('#')][0].replace(',', '').split()
            if end is not None and end > a and end not in normal_at: meet((end, normal(end - 1)), (a, normal(a - 1))); joined += 1
            end = int(words[4]); total += int(words[7])
            print(f'to level {end}: {total} long levels', flush=True)
        found = p.map(redo, skipped, 64)
    print(f'run from level 1001 to {end} (short starts from there to {2**K - 60}): {total} long levels, {len(skipped)} of them redone exactly; '
          f'{joined} chunks joined later than at their first levels')
    print('halts:', [f for f in found if f[0] == 'HALT'])
