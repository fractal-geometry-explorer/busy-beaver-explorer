"""Fast checks of the scripts in collatz-numerics (about 15 s).  usage: python3 collatz-numerics/test_numerics.py"""

from __future__ import annotations

import contextlib
import io
import os
import random
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import coalescence as co  # noqa: E402
import fourier_lemma1 as fl  # noqa: E402
from test_page_machine import PageMachine  # noqa: E402,F401  (runs with this suite)


class GapChain(unittest.TestCase):
    def test_chain_tracks_the_integers(self):
        """Run two real integers X0 = 3^a H + b, Y0 = 3^(a+p) H + c alongside the chain, feeding it X's parity;
        after every step the lower-exponent value X_t and the other Y_t satisfy Y_t = 3^p_t X_t + Z_t, where the
        exponent of each is its initial exponent plus its odd count."""
        rng = random.Random(5)
        P3 = co.Pow3()
        for _ in range(300):
            a, p = rng.randrange(4), rng.randrange(6)
            b, c = rng.randrange(-50, 50), rng.randrange(-50, 50)
            H = rng.getrandbits(400)
            vals = [3 ** a * H + b, 3 ** (a + p) * H + c]
            exps = [a, a + p]
            lo = 0  # index of the trajectory playing X
            pc, Z = p, c - 3 ** p * b
            if pc == 0 and Z < 0:
                lo, Z = 1, -Z
            for _ in range(200):
                X, Y = vals[lo], vals[1 - lo]
                self.assertEqual(exps[1 - lo] - exps[lo], pc)
                self.assertEqual(Y, 3 ** pc * X + Z)
                if pc == 0 and Z == 0:
                    break
                x = X & 1
                pn, Zn = co.gap_step(pc, Z, x, P3)
                for i in (0, 1):
                    exps[i] += vals[i] & 1
                    vals[i] = co.T(vals[i])
                if pc == 0 and x == 1 and (x + Z) & 1 == 0:
                    lo = 1 - lo  # X odd, Y even at equal exponents: gap_step puts the even input first
                pc, Z = pn, Zn
                if pc == 0 and Z < 0:
                    lo, Z = 1 - lo, -Z

    def test_direct_and_gap_agree(self):
        ts = [40, 160]
        d = co.simulate("direct", 1500, [1, 1000], ts, seed=11)
        g = co.simulate("gap", 1500, [1, 1000], ts, seed=12)
        for z in ("1", "1000"):
            for rd, rg in zip(d["z"][z], g["z"][z]):
                se = (rd["se"] ** 2 + rg["se"] ** 2) ** 0.5
                self.assertLess(abs(rd["P"] - rg["P"]), 4.5 * se + 1e-9, (z, rd, rg))
                self.assertGreater(rd["P"], 0.05)

    def test_meeting_is_absorbing(self):
        # once the integers meet with equal odd counts they stay together, so tau is a hitting time
        rng = random.Random(3)
        for _ in range(200):
            H = rng.getrandbits(300) | (1 << 300)
            X, Y, dx, met = H, H + 1, 0, None
            for t in range(150):
                if met is None and X == Y and dx == 0:
                    met = t
                if met is not None:
                    self.assertTrue(X == Y and dx == 0)
                dx += (X & 1) - (Y & 1)
                X, Y = co.T(X), co.T(Y)


class Fourier(unittest.TestCase):
    def test_small_range(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            rc = fl.main(["--t", "8-14", "--dil-tmax", "12"])
        self.assertEqual(rc, 0, out.getvalue())


if __name__ == "__main__":
    unittest.main(verbosity=1)
