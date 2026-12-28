#!/usr/bin/env python3
"""Which of the 14 local rules of busycoq's SOC5255Group.v hold for other machines (README.md, 28 December 2026).

SOC5255Group.v reduces each of its machines to the word map `sweep` through `rules tm q p r`: 14 rules on short tape pieces
(z = 00, o = 10, t = 1100 and four head forms), each checked by computation (`check_rules`). This writes a Coq file that takes the
upstream file up to the end of its `Diagonal` module and asks, for each machine and each rule on its own, whether the rule's check
goes through, then compiles it.

usage: socrules.py SOC5255Group.v BUSYCOQ_VERIFY_DIR
  (busycoq's verify/SOC5255Group.v at BB6 9400a31; BUSYCOQ_VERIFY_DIR with Individual62, Longitudinal, ES_v3, DivModCases and Helper
  compiled; Coq 8.20.1)"""
import os, subprocess, sys

TACS = ["intro; unfold left,send; esx", "plain 0 1 1 2", "plain 0 0 1 2", "plain 0 1 1 2", "plain 0 0 1 2", "digit 0",
        "plain 0 0 1 2", "plain 1 1 1 2", "check_seg", "check_seg", "digit 0", "plain 0 0 1 1", "digit 2", "intros []; check_side"]
NAMES = "emit atT pcT at11 pc11 at1 at0 pc0 pcEnd join1 jT j1 j0 jEnd".split()
MACHINES = [("1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---", "A B C"),   # upstream's TM52, as a control
            ("1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---", "A B C"),   # T45, the same states
            ("1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---", "B C D")]   # T45 from another start, the states of upstream's TM53


def main(src, vdir):
    s = open(src).read()
    out = s[:s.index('End Diagonal.') + len('End Diagonal.')] + """
Import Individual62 Longitudinal ES_v3 DivModCases String List Lia ZifyNat NArith.
Import ListNotations Diagonal.
Open Scope nat.
Open Scope list.
"""
    for i, (m, st) in enumerate(MACHINES):
        q, p, r = st.split()
        out += f'Module M{i}.\nDefinition tm := Eval compute in (TM_from_str "{m}").\nGoal rules tm BB62.{q} BB62.{p} BB62.{r}. Proof. constructor.\n'
        for k, (tac, name) in enumerate(zip(TACS, NAMES)):
            out += f'{k + 1}: tryif (assert_succeeds (solve [{tac}])) then idtac "{m} {name} holds" else idtac "{m} {name} FAILS".\n'
        out += f'Abort.\nEnd M{i}.\n'
    f = os.path.join(vdir, 'SOCRulesTest.v'); open(f, 'w').write(out)
    r = subprocess.run(['coqc', '-Q', '.', 'BusyCoq', 'SOCRulesTest.v'], cwd=vdir, capture_output=True, text=True)
    print('\n'.join(x for x in (r.stdout + r.stderr).split('\n') if 'holds' in x or 'FAILS' in x or 'Error' in x))


if __name__ == '__main__':
    if len(sys.argv) != 3: sys.exit(__doc__)
    main(*sys.argv[1:])
