"""trip_lean.py : `trip` of lean/Trip.lean and `trip` of trip_rules.py are the same rules (needs lean/check.sh to have been run).

    python3 trip_lean.py        about 2 minutes

Lean computes `trip` for 6,000 random rows and for 4,000 rows from the runs of X(0, M, b), b = 41 and 66 (c/tails.cpp, the last 200
cells of the tape at the arrivals 1 to 30000 where they change, cut at random places).  The results must be those of
trip_rules.py, also where the rules do not apply (none).  That module is what c/trip.cpp follows on the whole tapes of the runs.
LEAN and LEANLIB as for lean/check.sh.
"""
import os
import random
import shutil
import subprocess
import tempfile

from right_end import end_of
from round_rule import HERE
from trip_rules import PIECES, Unknown, token, trip

LEAN = os.environ.get('LEAN') or shutil.which('lean')
LIB = os.environ.get('LEANLIB') or os.path.join(os.path.dirname(LEAN), '..', 'lib', 'lean')
ROOT = os.path.join(HERE, '..')
HEAD = '''import Trip
open H124153 Piece
def show' : Piece → String
  | tok j => toString j
  | U => "U0" | H => "H0" | N w => s!"N{w}" | G w => s!"G{w}" | J w => s!"J{w}"
def one (R : Row) : IO Unit := IO.println <| match trip 300 R 0 with
  | none => "none"
  | some a => " ".intercalate (a.1.map show')
'''


def by_rules(row):
    try:
        return ' '.join(str(x) if token(x) else f'{x[0]}{x[1]}' for x in trip(row))
    except Unknown:
        return 'none'


def in_lean(row):
    names = [f'tok {x}' if token(x) else x[0] if x[0] in 'UH' else f'{x[0]} {x[1]}' for x in row]
    return f'  one [{", ".join(names)}]'


def rows_of_runs(directory, number):
    exe = os.path.join(directory, 'tails')
    subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, os.path.join(ROOT, 'c', 'tails.cpp')], check=True)
    rows = []
    for b in ('41', '66'):
        tapes = subprocess.run([exe, b, '30000'], check=True, capture_output=True, text=True).stdout.split()
        for tape in sorted(set(tapes)):
            row = [x for x in end_of(tape) if token(x) or x[0] != '?']
            if any(not token(x) for x in row):
                rows += [row[random.randrange(4):random.randint(8, 24)] for _ in range(4)]
    return random.sample(rows, number)


def main():
    random.seed(3)
    rows = [[random.choice(PIECES) for _ in range(random.randint(1, 6))] + [random.choice((0, 1, 2)) for _ in range(random.randint(0, 9))]
            for _ in range(6000)]
    with tempfile.TemporaryDirectory() as directory:
        rows += rows_of_runs(directory, 4000)
        source = os.path.join(directory, 'Rows.lean')
        with open(source, 'w') as f:
            f.write(HEAD)
            for i in range(0, len(rows), 100):
                f.write('#eval show IO Unit from do\n' + '\n'.join(map(in_lean, rows[i:i + 100])) + '\n')
        path = ':'.join([LIB, os.path.join(ROOT, '..', '..', 'tools', 'lean', 'out'), os.path.join(ROOT, 'lean', 'out')])
        out = subprocess.run([LEAN, source], check=True, capture_output=True, text=True, env={**os.environ, 'LEAN_PATH': path}).stdout
    got = out.splitlines()
    want = [by_rules(row) for row in rows]
    for name, part in (('random rows', slice(0, 6000)), ('rows from the runs', slice(6000, None))):
        none = want[part].count('none')
        print(f'{name}: {len(want[part])}, the same in {sum(a == b for a, b in zip(got[part], want[part]))}; the rules do not apply to {none}')
    assert got == want


if __name__ == '__main__':
    main()
