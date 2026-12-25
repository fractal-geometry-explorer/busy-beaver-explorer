"""Write lean/Core.lean and lean/CoreSeps.lean: the cursor core's rules, ported from the folder of
1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA--- (same table: rename A->D, B->E, C->C, D->A, E->B, F->F and exchange left
and right).  The rules are kept in that machine's letters and orientation, on its own copy of the table;
lean/Crossing.lean carries them over to this machine.

usage: python3 port_core.py        (from anywhere in the repository)
"""
import os
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, '../../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/lean')
OUT = os.path.join(HERE, '../lean')
NOTE = '''/-! Ported by `py/port_core.py` from the folder of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`, which has the
same table up to renaming and mirroring; do not edit by hand.  Everything here is in that machine's letters. -/

'''
mach = open(os.path.join(SRC, 'Machine.lean')).read()
table = mach[mach.index('/-- The states. -/'):mach.index("/-- The machine's text form")] + 'abbrev steps := TM.steps trans\n\n'
core = open(os.path.join(SRC, 'Core.lean')).read().replace('H44840', 'H4608')
core = core.replace('import Machine\n', 'import Machine\n\n' + NOTE.rstrip() + '\n', 1)
core = core.replace('open TM\n', 'open TM\n\n' + table.rstrip() + '\n', 1)
open(os.path.join(OUT, 'Core.lean'), 'w').write(core)
seps = open(os.path.join(SRC, 'CoreSeps.lean')).read().replace('H44840', 'H4608')
seps = seps.replace('import TM.ListFrame\n', 'import TM.ListFrame\n\n' + NOTE.rstrip() + '\n', 1)
open(os.path.join(OUT, 'CoreSeps.lean'), 'w').write(seps)
