"""The block model of the local run (ModelRules.lean, ModelRun.lean) as a table for tools/py/evmodel.py.

    python3 tools/py/evmodel.py holdouts/<machine>/lean/model_spec.py --check   # compare with the files here
    python3 holdouts/<machine>/lean/modelrules.py                              # rewrite ModelRules.lean
"""
from evmodel import Ev, Glue, Rec, ex

MACHINE = '1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---'
NAMESPACE = 'H103424'
IMPORTS = ['Map']
GEN_NAME = 'modelrules.py'

# One cell left of a finished event (`glue`), in the order of its match.
GLUE = [
    Glue('C', 'C', 'l+1', ex('D', 'l+2'), generic=True),
    Glue('D', 'D', 'l+1', ex('F', 'l+2'), generic=True),
    Glue('E', 'E', 'l+1', ex('B', 1, ['l'])),
    Glue('A2', 'A', 'l+2', ex('C', 2, ['l'])),
    Glue('A1', 'A', 1, ex('A', 2)),
    Glue('F', 'F', 'l+1', halt=True),
]

# The events (`ev`), in the order of its match: (name, state, token cells, ones, outcome).
EVENTS = [
    Ev('F1', 'F', 1, 'l+1', halt=True),
    Ev('F2', 'F', 2, 'l+1', halt=True),
    Ev('D2', 'D', 2, 'l+1', halt=True),
    Ev('C1', 'C', 1, 'l+1', ex('C', 'l+3')),
    Ev('C2', 'C', 2, 'l+1', ex('E', 'l+4')),
    Ev('D1', 'D', 1, 'l+1', ex('E', 'l+3')),
    Ev('E1', 'E', 1, 'l+1', ex('C', 2, ['l'])),
    Ev('E2', 'E', 2, 'l+7', ex('D', 3, [1, 1, 1, 'l'])),
    # (E, 2, 5): the event (B, 2, 1) on Y, then an event on a wall token and two glue cells
    Rec('E25', 'E', 2, 5, 'B', 1, [2, 1, 'g', 'g']),
    Ev('A1', 'A', 1, 'l+2', ex('A', 3, ['l'])),
    Ev('A2one', 'A', 2, 1, ex('A', 3, [0])),
    Ev('A2', 'A', 2, 'l+2', ex('C', 4, ['l'])),
    Ev('B1', 'B', 1, 'l+6', ex('D', 3, [1, 1, 'l'])),
    Ev('B2', 'B', 2, 'l+3', ex('A', 3, [1, 'l'])),
    Ev('B20', 'B', 2, 0, ex('C', 4, absorb=True)),
    # (B, 2, 1) and (B, 2, 2): the event (B, 2) on the first block of Y, then one on the outer token
    Rec('B21', 'B', 2, 1, 'B', 'hd', [2, 1]),
    Rec('B22', 'B', 2, 2, 'B', 'hd', [2, 2]),
]

# The order of the lemmas in ModelRules.lean (as first written by hand).
LEMMA_ORDER = ['evA1', 'evA2one', 'evA2', 'evB1', 'evB2', 'evC1', 'evC2', 'evD1', 'evE1', 'evE2', 'evB20',
               'glueB22', 'glueB21', 'glueE25', 'gC', 'gD', 'gE', 'gA2', 'gA1']

# The termination statement: (state, token, ones, fuel, outcome predicate applied to the size, name of its IH).
TOTAL = [
    ('B', 2, 1, '4 * (1 + ysz Y) + 2', 'O1 (1 + ysz Y)', 'ih1'),
    ('B', 2, 2, '4 * (2 + ysz Y) + 4', 'O2 (2 + ysz Y)', 'ih2'),
    ('E', 2, 5, '4 * (1 + ysz Y) + 3', 'OE (5 + ysz Y)', 'ihE'),
]
