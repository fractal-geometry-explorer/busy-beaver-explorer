"""Writes lean/Words.lean, lean/blocks/B0..B7.lean and lean/Halts.lean from the output of c/cascade.cpp.

    python3 gen_blocks.py DIR run.log      (DIR, run.log: as written by `cascade run`)

Lean trusts nothing of it: each block's word, guesses and output are only the statement that `check` evaluates.
"""
import os
import re
import sys

NAME = {'A': 'A', 'C': 'C', 'D': 'D', 'F': 'F', 'E': 'E0', 'e': 'E1', 'X': 'X', 'Y': 'Y'}
FILES = 8
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean')
OPEN, END = 'namespace H69753.Cascade\n\n', '\nend H69753.Cascade\n'


def main():
    folder, log = sys.argv[1], open(sys.argv[2]).read()
    size = {}
    for m in re.finditer(r'^(\d+): depth \d+ block 2\^(\d+),', log, re.M):
        size[int(m[1])] = int(m[2])
    halt = int(re.search(r'^HALT.*\n(\d+):', log, re.M)[1])
    last = max(size)

    def word(k):
        toks = open(f'{folder}/w{k}').read().split()
        return '[' + ', '.join(f'(.{NAME[t[0]]}, {int(t[1:])})' for t in toks) + ']'

    def guesses(k):
        return '[' + ', '.join(open(f'{folder}/g{k}').read().split()) + ']'

    with open(f'{HERE}/Words.lean', 'w') as f:
        f.write('import Fast\n\n/-! The words that pass from block to block. Written by `py/gen_blocks.py`. -/\n\n' + OPEN)
        f.write('\n'.join(f'def w{k} : Wd := {word(k)}' for k in range(last + 1)) + '\n' + END)
    # the blocks go round the files, so that the long ones (the last thirty) are spread evenly
    for i in range(FILES):
        with open(f'{HERE}/blocks/B{i}.lean', 'w') as f:
            f.write('import Words\n\n/-! What blank blocks of the cascade do with the words. Written by `py/gen_blocks.py`. -/\n\n' + OPEN)
            f.write('\n'.join(f'theorem c{k} : check .{"hlt" if k == halt else "ok"} {size[k]} w{k} {guesses(k)} w{k + 1} = true := '
                              'by native_decide' for k in range(i, last, FILES)) + '\n' + END)
    steps = [f'.step c{k} <|' for k in range(halt)] + [f'.here c{halt} takes{halt + 1}']
    lines = '\n  '.join(' '.join(steps[i:i + 7]) for i in range(0, len(steps), 7))
    with open(f'{HERE}/Halts.lean', 'w') as f:
        f.write('import Source\n' + ''.join(f'import blocks.B{i}\n' for i in range(FILES)) + f'''
/-!
# The machine halts

The word `w0` that the right part sends to the left passes through {halt} blank blocks and makes the machine halt in the next one.
Written by `py/gen_blocks.py`.
-/

{OPEN}/-- The blank left side can take what is sent on before the halt. -/
theorem takes{halt + 1} : Takes w{halt + 1} :=
  {' '.join(f'.step c{k} <|' for k in range(halt + 1, last))} takes_nil

/-- The word `w0` makes the machine halt in block {halt}. -/
theorem stops0 : Stops w0 :=
  {lines}

/-- The right part of the tape sends the word `w0` to the left. -/
theorem source : src 1000000 (den w0) [] [] .A = true := by native_decide

/-- **The machine halts from the blank tape.** -/
theorem halts : HaltsFromBlank := halts_of_src source stops0
{END}
#print axioms H69753.Cascade.halts
''')


main()
