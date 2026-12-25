"""trip_lean.py : lean/Trip.lean and lean/Whole.lean follow the same rules as the Python modules that were tested on the runs.

    python3 trip_lean.py        about 2 minutes, after lean/check.sh

1. `trip (unknown _)`, a row in front of a tape of which nothing is known, against `trip` of trip_rules.py: 6,000 random rows and 4,000 rows
   from the runs of X(0, M, b), b = 41 and 66.  The results must be equal, also where the rules do not apply (none).
2. `visitsRow`, the whole tape with blank tape at the end, against the runs themselves: the last pieces of the tape at an arrival, and its last
   120 cells at the next arrival, which one of at most 12 visits must give; if not, at least the last 40.  0 visits: only cells further to
   the left have changed.
The rows are taken from the last 200 cells of the tape (c/tails.cpp) at the arrivals 1 to 30000 where they change.
LEAN and LEANLIB as for lean/check.sh.
"""
import os
import random
import shutil
import subprocess
import tempfile
from collections import Counter

from right_end import end_of, text
from round_rule import HERE
from trip_rules import PIECES, Unknown, token, trip

LEAN = os.environ.get('LEAN') or shutil.which('lean')
LIB = os.environ.get('LEANLIB') or os.path.join(os.path.dirname(LEAN), '..', 'lib', 'lean')
ROOT = os.path.join(HERE, '..')
HEAD = '''import Whole
open H124153 Piece
def name : Piece → String
  | tok j => toString j
  | U => "U0" | H => "H0" | N w => s!"N{w}" | G w => s!"G{w}" | J w => s!"J{w}"
def one (R : Row) : IO Unit := IO.println <| match trip (unknown fun _ => TM.blank) 300 R 0 with
  | none => "none"
  | some a => " ".intercalate (a.1.map name)
def bit (s : List Bool) : String := String.ofList (s.map fun b => if b then '1' else '0')
def cells (s : String) : List Bool := s.toList.map (· == '1')
def after (next : String) : Nat → Row × List Bool → Nat → String
  | 0, _, _ => "none"
  | n + 1, a, k => if ((bit (a.1.cells ++ a.2)).dropEndWhile '0').toString.endsWith next then toString k else
    match visitRow 100000 a with
    | none => "stuck"
    | some b => after next n b (k + 1)
def run (tape next : String) : IO Unit := IO.println (after next 13 (parse 400 (cells (tape ++ "00000000"))) 0)
'''


def by_rules(row):
    try:
        return ' '.join(str(x) if token(x) else f'{x[0]}{x[1]}' for x in trip(row))
    except Unknown:
        return 'none'


def in_lean(row):
    names = [f'tok {x}' if token(x) else x[0] if x[0] in 'UH' else f'{x[0]} {x[1]}' for x in row]
    return f'  one [{", ".join(names)}]'


def changes(directory):
    """the tapes at two arrivals in a row, if the last 200 cells are not the same"""
    exe = os.path.join(directory, 'tails')
    subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, os.path.join(ROOT, 'c', 'tails.cpp')], check=True)
    found = set()
    for b in ('41', '66'):
        tapes = subprocess.run([exe, b, '30000'], check=True, capture_output=True, text=True).stdout.split()
        found.update((x, y) for x, y in zip(tapes, tapes[1:]) if x != y)
    return sorted(found)


def lean(directory, lines):
    source = os.path.join(directory, 'Rows.lean')
    with open(source, 'w') as f:
        f.write(HEAD)
        for i in range(0, len(lines), 100):
            f.write('#eval show IO Unit from do\n' + '\n'.join(lines[i:i + 100]) + '\n')
    path = ':'.join([LIB, os.path.join(ROOT, '..', '..', 'tools', 'lean', 'out'), os.path.join(ROOT, 'lean', 'out')])
    return subprocess.run([LEAN, source], check=True, capture_output=True, text=True, env={**os.environ, 'LEAN_PATH': path}).stdout.split('\n')[:-1]


def main():
    random.seed(3)
    rows = [[random.choice(PIECES) for _ in range(random.randint(1, 6))] + [random.choice((0, 1, 2)) for _ in range(random.randint(0, 9))]
            for _ in range(6000)]
    with tempfile.TemporaryDirectory() as directory:
        pairs = changes(directory)
        for tape, _ in random.choices(pairs, k=4000):
            row = [x for x in end_of(tape) if token(x) or x[0] != '?']
            rows.append(row[random.randrange(4):random.randint(8, 24)])
        got, want = lean(directory, [in_lean(row) for row in rows]), [by_rules(row) for row in rows]
        for name, part in (('random rows', slice(0, 6000)), ('rows from the runs', slice(6000, None))):
            print(f'1. {name}: {len(want[part])}, the same in {sum(a == b for a, b in zip(got[part], want[part]))}; '
                  f'the rules do not apply to {want[part].count("none")}')
        assert got == want
        for cells in (120, 40):
            visits = lean(directory, [f'  run "{text(end_of(x))}" "{y[-cells:]}"' for x, y in pairs])
            print(f'2. {len(pairs)} changes at the right end; visits that give the last {cells} cells: {sorted(Counter(visits).items())}')
            pairs = [pair for pair, n in zip(pairs, visits) if n == 'none']
            assert 'stuck' not in visits
    assert not pairs


if __name__ == '__main__':
    main()
