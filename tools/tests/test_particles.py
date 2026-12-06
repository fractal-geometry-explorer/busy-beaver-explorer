"""Tests of tools/particles: for one machine of each family, the diagram drawn from the cycle-level model equals the
one cut from a direct run of the machine, row for row (tape and step count), and the psnap sample points agree with
the (1110)^n machine's own py/particles.py.

usage: python3 tools/tests/test_particles.py   (a few seconds)
"""
import os
import subprocess
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "particles"))

import particles as P  # noqa: E402


def rows(d):
    return [(f["lo"], f["hi"], [(x, w, k, d["labels"][l]) for x, w, k, l in f["s"]]) for f in d["frames"]]


class TestParticles(unittest.TestCase):
    MACHINES = [P.G01, P.G01_MIRROR, P.PS, "1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---",
                "1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA", "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---",
                "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---", P.V5]

    def test_model_equals_machine(self):
        for m in self.MACHINES:
            with self.subTest(machine=m):
                c = P.family_of(m).check(10 ** 6, 150)
                self.assertTrue(c["ok"], c)
                self.assertEqual(c["compared"], 150)

    def test_diagram_rows_agree(self):
        # the diagrams themselves (not only the states) agree where the two sources sample the same rows
        for m in ("1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---", P.PS):
            with self.subTest(machine=m):
                f = P.family_of(m)
                a = P.diagram(f, m, "model", f.model_frames(10 ** 6, 40, 1), 10 ** 6, 1)
                b = P.diagram(f, m, "machine", f.machine_frames(a["frames"][0]["t"] and int(a["frames"][0]["t"]), 40, 1),
                              10 ** 6, 1)
                self.assertEqual(rows(a), rows(b))

    def test_psnap_sweep_starts(self):
        out = subprocess.run([sys.executable, os.path.join(P.HOLD, P.PS, "py", "particles.py"), "3000"],
                             capture_output=True, text=True, check=True).stdout
        want = [int(l.split()[0]) for l in out.splitlines() if l.strip()]
        got = [k for k, _ in P.PS1110(P.PS).direct(0, len(want))]
        self.assertEqual(got, want)


if __name__ == "__main__":
    unittest.main()
