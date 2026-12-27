#!/usr/bin/env python3
"""Write lean/DMRules.lean and lean/DMMap.lean: DeepMind's halts-iff map, proved here (tools/deepmind/dmproof.py).

This machine's table is that of 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB, renamed and mirrored, started in another
state, and the maps have the same states.  So the tape of each state is taken from that machine's py/dmspec.json, mirrored
and renamed here; nothing is fetched.  Lean is the judge: a wrong tape or a wrong run fails to check.

    python3 py/dmrules.py --install
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'deepmind'))
import dmproof as dp  # noqa: E402

M = '1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---'
SISTER = '1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB'
NAME = dict(zip('ABCDEF', 'CABFDE'))      # the sister's states in this machine's names


def check_names():
    """The sister's table, mirrored and renamed, is this machine's."""
    t, s = M.split('_'), SISTER.split('_')
    for q, row in zip('ABCDEF', s):
        for i in (0, 3):
            a = row[i:i + 3]
            b = a if a == '---' else a[0] + {'L': 'R', 'R': 'L'}[a[1]] + NAME[a[2]]
            assert t['ABCDEF'.index(NAME[q])][i:i + 3] == b


def main():
    check_names()
    spec = json.load(open(os.path.join(ROOT, 'holdouts', SISTER, 'py', 'dmspec.json')))['templates']
    cons, _, _ = dp.read_map(os.path.join(ROOT, 'holdouts', M, 'lean', 'DeepMindMap.lean'))

    def template(_enc, _defs, st, args):
        c = dp.Config.parse(spec[st])
        env = dict(zip(cons[st], args))

        def sub(seq, rev):
            out = []
            for t in seq:
                if isinstance(t, dp.Rep):
                    out.append(dp.Rep(tuple(reversed(t.word)) if rev else t.word, dp.subst(t.n, env)))
                else:
                    out.append(t)
            return out
        # nearest cell first on each side; the sides change places, and the head's cell stays the first on the right
        left, right = sub(c.right[1:], False), [c.right[0]] + sub(list(reversed(c.left)), True)
        q = c.state if isinstance(c.state, int) else 'ABCDEF'.index(c.state)
        return 'ABCDEF'.index(NAME['ABCDEF'[q]]), left, right

    dp.template, dp.read_defs, dp.read_encode = template, lambda src: {}, lambda src, defs: {}
    ns, rules, enc_lines, cases, sp, sst, sargs, _ = dp.generate(M, os.devnull)
    dp.write(M, ns, rules, enc_lines, cases, sp, sst, sargs)
    if '--install' in sys.argv:
        dp.install(M)


if __name__ == '__main__':
    main()
