#!/usr/bin/env python3
"""The rounds of the countdown after the present counter, as Lean files (lean/Rounds1.lean ..., lean/Far.lean).

usage: talk.py DUO WORK [ROUNDS]     DUO = the program made from tools/signal/duo.cpp, WORK = an empty folder

Reads the first tape `c0` from lean/Start.lean, follows ROUNDS rounds (default 12) with DUO (results in WORK: the log
and the tape st.N after round N) and writes the Lean files. Lean computes every round again; nothing here is trusted.

Where a round is cut depends on the time each trial gets, so another run can give other rounds (the ones in lean/ were
made on a busy computer). They are then another way to divide the same run of the machine.
"""
import os
import re
import subprocess
import sys

MACHINE = '1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE'
LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean')
# how the rounds are shared out over the files (round 9 alone takes a third of the time)
FILES = [(1, 8), (9, 9), (10, 12)]


def first_tape():
    s = open(os.path.join(LEAN, 'Start.lean')).read()
    words = int(re.search(r'def c0 .*List\.replicate (\d+) ', s).group(1))
    w, n = re.search(r'def r5 .*:= \((\d+), (0x[0-9a-f]+)\)', s).groups()
    return '00101' * words, bin(int(n, 16))[2:].zfill(int(w))[::-1], 'E'


def follow(duo, work, rounds):
    with open(os.path.join(work, 'start'), 'w') as f:
        f.write('\n'.join(first_tape()) + '\n')
    cmd = f'ulimit -s unlimited; HK=2 {os.path.abspath(duo)} {MACHINE} {rounds} 1e6 12 200 < start > log'
    subprocess.run(['bash', '-c', cmd], cwd=work, check=True)


def num(s):
    return f"({len(s)}, {hex(sum(1 << i for i, c in enumerate(s) if c == '1'))})"


def tape(work, i):
    left, right, q = open(os.path.join(work, f'st.{i}')).read().split()
    return f'Talk.St St := ⟨{num(left)},\n  {num(right)}, .{q}⟩'


def write_rounds(work, data, k, lo, hi):
    s = f'import Start\n\n/-! Rounds {lo} to {hi} of the countdown, written by `py/talk.py`. -/\n\nnamespace H30773.Countdown\n\nopen TM TM.Talk\n'
    if lo > 1:
        s += f'\n/-- The tape after round {lo - 1}, as in the file before. -/\ndef b{lo - 1} : {tape(work, lo - 1)}'
    for i in range(lo, hi + 1):
        plain, n, *word = data[i - 1]
        word = ', '.join(f'(.{x[0]}, .{x[1]})' for x in word)
        before = f'b{lo - 1}' if i == lo > 1 else f'c{i - 1}'
        s += f'\ndef c{i} : {tape(work, i)}\ndef d{i} : Round St := ⟨{plain}, [{word}], {n}⟩\n'
        s += f'theorem round{i} : gets {before} d{i} c{i} = true := by native_decide\n'
    open(os.path.join(LEAN, f'Rounds{k}.lean'), 'w').write(s + '\nend H30773.Countdown\n')


def write_far(data, files):
    last = files[-1][1]
    total = 2 * sum(int(d[1]) for d in data[:last])
    e = len(str(total)) - 1
    s = ''.join(f'import Rounds{k}\n' for k in range(1, len(files) + 1))
    s += f'''
/-!
# No halt in 10^{e} steps

The {last} rounds one after the other. The number of steps of a round is at least twice the number of its exchanges.
-/

namespace H30773.Countdown

open TM TM.Talk

/-- The run from blank tape is at the tape `c{last}` after at least this many steps. -/
theorem reaches : At {total} c{last} := by
  have h0 : At 0 c0 := let ⟨m, _, e⟩ := start; ⟨m, Nat.zero_le _, e⟩
'''
    for lo, hi in files:
        if lo > 1:
            s += f'  rw [show c{lo - 1} = b{lo - 1} from rfl] at h{lo - 1}\n'
        s += ''.join(f'  have h{i} := h{i - 1}.round d{i} round{i}\n' for i in range(lo, hi + 1))
    s += f'''  obtain ⟨m, hm, e⟩ := h{last}
  exact ⟨m, Nat.le_trans (by decide +kernel) hm, e⟩

/-- **No halt from blank tape in the first 10^{e} steps.** -/
theorem no_halt (n : Nat) (h : n ≤ 10 ^ {e}) : ∃ c, steps n init = some c :=
  reaches.no_halt n (Nat.le_trans h (by decide +kernel))

end H30773.Countdown
'''
    open(os.path.join(LEAN, 'Far.lean'), 'w').write(s)


if __name__ == '__main__':
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    rounds = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    follow(sys.argv[1], sys.argv[2], rounds)
    data = [ln.split()[1:] for ln in open(os.path.join(sys.argv[2], 'log')) if ln.startswith('data')][:rounds]
    if len(data) < rounds:
        sys.exit(f'only {len(data)} rounds, see {sys.argv[2]}/log')
    files = [(lo, min(hi, rounds)) for lo, hi in FILES if lo <= rounds]
    if rounds > files[-1][1]:
        files.append((files[-1][1] + 1, rounds))
    for k, (lo, hi) in enumerate(files, 1):
        write_rounds(sys.argv[2], data, k, lo, hi)
    write_far(data, files)
