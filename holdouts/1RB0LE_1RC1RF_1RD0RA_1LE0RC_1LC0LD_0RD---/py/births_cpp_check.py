"""c/births.cpp against births.py: the same round number and the same tape, block for block, after chosen numbers of births.

usage: g++ -O2 -std=c++17 -DBIG -o /tmp/births ../c/births.cpp -lgmpxx -lgmp
       python3 births_cpp_check.py /tmp/births [BIRTHS,BIRTHS,...] [MACHINE ...]
"""
import subprocess, sys
import births as B


def show(s):
    f = lambda x, c: ' (' + ''.join(' ' + (w if w == '|' else '"%s"' % w) + ' ' + str(n) for w, n in x) + ')' + str(c)
    return str(s.m) + ''.join(f(*k) for k in s.L.b) + ' ^' + ''.join(f(*k) for k in reversed(s.R.b))


sys.set_int_max_str_digits(0)
exe = sys.argv[1]
at = [int(x) for x in (sys.argv[2] if len(sys.argv) > 2 else '5,20,100,300,777,1500').split(',')]
for m in sys.argv[3:] or B.CORE:
    e0, st = B.CORE[m]
    s, _ = B.machine(m)
    for n in at:
        while s.births < n: s.step()
        o = subprocess.run([exe, 'dump', e0, st, str(n)], capture_output=True, text=True).stdout.split('\n')
        if o[:2] != [str(s.rounds), show(s)]: sys.exit(f'{m}: MISMATCH after {n} births')
    print(m, 'ok: the same tape after', ', '.join(map(str, at)), 'births')
