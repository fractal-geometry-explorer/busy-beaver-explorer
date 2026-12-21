import sys, multiprocessing as mp, time, signal
from sba import *
from learn import load
def job(args):
    name, tm, mir, typ, seedi, L, J, j = args
    signal.alarm(100)
    try:
        T = parse_tm(tm, mir); sm = load(name + '.txt', 0); lists = sm[typ]
        A, status = attempt(T, typ, lists[seedi], L, J, j, maxnt=40000, fuel=200000, maxword=2500, maxshapes=5000)
        acc = ''
        if status == 'CLOSED':
            acc = ''
        return (name, '%s,%d,%d' % (chr(65 + typ[0]), typ[1], typ[2]), seedi, 'L', L, 'J', J, 'j', j, status, '%.1fs' % A.time, len(A.prods), len(A.C), acc)
    except BaseException as e:
        return (name, typ, seedi, 'L', L, 'J', J, 'j', j, 'EXC ' + type(e).__name__)
if __name__ == '__main__':
    cands = [l.split() for l in open('cands.txt')]
    which = [int(x) for x in sys.argv[1].split(',')]
    jobs = []
    for i in which:
        tm, mir = cands[i - 1]; name = 'c%d' % i
        sm = load(name + '.txt', 0)
        types = sorted(sm, key=lambda t: -len(sm[t]))[:1]
        for typ in types:
            if len(sm[typ]) < 300: continue
            for seedi in (100,):
                for J in (2, 1, 3):
                    for L in (1, 2):
                        for j in (0, 1, 2):
                            jobs.append((name, tm, mir == '1', typ, seedi, L, J, j))
    with mp.Pool(4, maxtasksperchild=1) as p:
        for r in p.imap_unordered(job, jobs):
            print(*r); sys.stdout.flush()
