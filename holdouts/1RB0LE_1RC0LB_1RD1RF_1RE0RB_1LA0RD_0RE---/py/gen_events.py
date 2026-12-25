"""Writes lean/Events.lean: the turns at every kind of defect met in the runs, with bbtools.symtm.prove
(run from this folder).  Tapes as in symtm: `L <cells> A> 1 (10)^y+2 1 R`, `S = 0 1 1 0 0`."""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '../../../tools/py'))
from bbtools import symtm
from bbtools.machine import Machine, STATES
M = '1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---'
S = '0 1 1 0 0'
Y = '(10)^y+2'
CLUSTER = '0 1 1 1 1 0 0'      # the separators and empty blocks of `0 <0> 1 <0> 1 <0> 1 <1> 0`
# name, tape left of the signal, the same in blocks
T = [
 ('S0_0', S + ' 0', 'S <0> 0'),
 ('S1_0', S + ' 1 0 0', 'S <1> 0'),
 ('frozen', '0 1 1', '0 <0> 1 <0> 1'),
 ('a00', '(10)^a+1 0 0', '<a+1> 0 <0> 0'),
 ('S000', S + ' 0 0', 'S <0> 0 <0> 0'),
 ('a010', '(10)^a 0 1 0 0', '<a> 0 <1> 0'),
 ('x110', '(10)^x+2 1 1 0 0', '<x+2> 1 <1> 0'),
 ('S110', S + ' 1 1 0 0', 'S 1 <1> 0'),
 ('S1110', S + ' 1 0 1 1 0 0', 'S <1> 1 <1> 0'),
 ('frozen3', '0 1 1 1', '0 <0> 1 <0> 1 <0> 1'),
]
out, m = [], Machine.parse(M)


def add(name, a, stop, doc):
    c = symtm.Config.parse(a)
    symtm.run(m, c, stop, rotate=True, max_moves=6000)
    c.steps = symtm.lin(0)
    txt, fin = symtm.prove(M, name, a, c, doc=doc, rotate=True, max_seg=40)
    print(name, a, '=>', fin, 'steps', fin.steps)
    out.append(txt)


D, E, F = (STATES.index(q) for q in 'DEF')
at_ctx = lambda k: k.state == D and len(k.right) == 1 and isinstance(k.right[0], symtm.Ctx)
at_end = lambda k: k.state == D and k.right == [symtm.Blank()]
for name, c, blocks in T:
    add('turn_' + name, f'L {c} A> 1 {Y} 1 R', at_ctx, f'The turn at `{blocks}`, first right block at least 2.')
add('turn_edge', f'0^inf A> 1 {Y} 1 R', at_ctx, 'The left end of the tape, with no defect at all: `<2> S` is put in front.')
for name, c, blocks in T:
    for y in (0, 1):
        if y == 1 and name in ('x110', 'S110'):
            continue                                  # the signal runs on into the block before: not one turn
        add(f'short{y}_{name}', f'L {c} A> 1 ' + '1 0 ' * y + '1 0^inf', at_end,
            f'The turn at `{blocks}` in a zone of one block `<{y}>`, up to the blank end.')
rec = lambda k: k.state == E and k.right == [symtm.Blank()] and bool(k.left) and k.left[-1] == 1
add('end_one', 'L D> 1 0 1 0^inf', rec, 'The last block was 1: two more units on the block before it.')
add('end_zero', 'L D> 1 0^inf', rec, 'The last block was 0: the defect freezes as `0 <0> 1 <0> 1`.')
halt = lambda k: k.state == F and bool(k.right) and k.right[0] == 1
add('cluster_run', f'0^inf 1 0 {CLUSTER} A> 1 1 R', halt,
    'The signal meets `<1> 0 <0> 1 <0> 1 <0> 1 <1> 0` at the left end of the tape: `F` comes to read a 1.')
body = symtm.rules_file('Machine', 'H3006', out, 'The turns at the rare defects of 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---, written by `py/gen_events.py` (bbtools.symtm.prove).')
open(os.path.join(here, '../lean/Events.lean'), 'w').write(body)
