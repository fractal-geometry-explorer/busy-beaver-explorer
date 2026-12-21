"""Monte Carlo tests of the coalescence estimate (1) of the Collatz L-hardness draft (collatz_logspace.pdf, Appendix A).

T(x) = x/2 for even x, (3x+1)/2 for odd x.  For H uniform in the 2-adic integers and an integer z, the draft claims

    Pr(H and H + z have not met with equal odd counts by time t)  <=  C0 * sqrt((1 + log(2 + |z|)) / (t + 1)).

Everything in the draft's Lemma 1 rests on this being a pure 1/sqrt(t) rate: an extra log t factor would make the
reduction superpolynomial.  Two independent estimates of Pr(tau > t):

  direct   runs the two integers H and H + z under T with exact Python integers.  H has enough random bits that the
           trajectories never reach the small cycles in the horizon, so a meeting of the integers with equal odd counts
           is exactly the 2-adic event (both affine forms T^t(H + 2^t V) = T^t(H) + 3^u V then agree for every V).

  gap      runs the two-variable chain of Appendix A, which is what the proof analyses: the pair is kept as
           Y = 3^p X + Z with p >= 0, the parity x of X is a fair bit, y = (x + Z) mod 2, and
               p' = p + y - x,   Z' = (3^y Z + y - 3^p' x) / 2,
           swapping the roles of X and Y when p' would be -1.  (p, Z) = (0, 0) is absorbing and is the meeting.
           It needs no bits of H, so it reaches much longer horizons; it should agree with `direct` in distribution.

If the rate is C/sqrt(t), the column sqrt(t) * P(tau > t) levels off as t grows.

usage:
  python3 collatz-numerics/coalescence.py direct --runs 3000 --z 1 1000 --t 160 640 2560
  python3 collatz-numerics/coalescence.py gap --runs 4000 --z 1 1000 --t 2560 10240 40960 163840
  add --seed N for a reproducible run, --json for machine-readable output.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys


def T(x: int) -> int:
    return (3 * x + 1) >> 1 if x & 1 else x >> 1


def direct_tau(z: int, tmax: int, rng: random.Random) -> int:
    """First t <= tmax with T^t(H) == T^t(H + z) and equal odd counts, else tmax + 1."""
    # The integers lose about 0.2 bits a step on average; t + 64 + log|z| bits keep them far from the small cycles.
    bits = tmax + 64 + abs(z).bit_length()
    H = rng.getrandbits(bits) | (1 << bits)
    X, Y, dx = H, H + z, 0  # dx = (odd count of X) - (odd count of Y)
    for t in range(tmax + 1):
        if X == Y and dx == 0:
            return t
        dx += (X & 1) - (Y & 1)
        X, Y = T(X), T(Y)
    return tmax + 1


class Pow3:
    def __init__(self) -> None:
        self.p = [1]

    def __getitem__(self, a: int) -> int:
        p = self.p
        while len(p) <= a:
            p.append(p[-1] * 3)
        return p[a]


def gap_step(p: int, Z: int, x: int, P3: Pow3) -> tuple[int, int]:
    """One step of the Appendix A chain Y = 3^p X + Z (p >= 0), given the fair parity bit x of X."""
    y = (x + Z) & 1  # 3^p is odd
    q = p + y - x
    if q < 0:
        # p = 0, X odd, Y even: put the even input first.  Then X~ = Y, Y~ = X = X~ - Z, parities 0 and 1.
        Z, x, y, q = -Z, 0, 1, 1
    return q, (P3[y] * Z + y - P3[q] * x) >> 1


def gap_tau(p0: int, z: int, tmax: int, rng: random.Random, P3: Pow3) -> int:
    """First t <= tmax at which the chain started at (p0, z) is at (0, 0), else tmax + 1."""
    p, Z = p0, z
    if p == 0 and Z < 0:  # tie: order so that the displacement is nonnegative (only |Z| matters at p = 0)
        Z = -Z
    getbit = rng.getrandbits
    for t in range(tmax + 1):
        if p == 0 and Z == 0:
            return t
        p, Z = gap_step(p, Z, getbit(1), P3)
        if p == 0 and Z < 0:
            Z = -Z
    return tmax + 1


def survival(taus: list[int], ts: list[int]) -> list[dict]:
    n = len(taus)
    rows = []
    for t in ts:
        k = sum(1 for tau in taus if tau > t)
        pr = k / n
        se = math.sqrt(pr * (1 - pr) / n)
        rows.append({"t": t, "survivors": k, "P": pr, "se": se, "sqrt_t_P": math.sqrt(t) * pr,
                     "sqrt_t_se": math.sqrt(t) * se})
    return rows


def simulate(mode: str, runs: int, zs: list[int], ts: list[int], seed: int | None, p0: int = 0) -> dict:
    rng = random.Random(seed)
    P3 = Pow3()
    tmax = max(ts)
    out = {"mode": mode, "runs": runs, "p0": p0, "seed": seed, "z": {}}
    for z in zs:
        if mode == "direct":
            taus = [direct_tau(z, tmax, rng) for _ in range(runs)]
        else:
            taus = [gap_tau(p0, z, tmax, rng, P3) for _ in range(runs)]
        out["z"][str(z)] = survival(taus, ts)
    return out


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("mode", choices=["direct", "gap"])
    ap.add_argument("--runs", type=int, default=2000)
    ap.add_argument("--z", type=int, nargs="+", default=[1, 1000])
    ap.add_argument("--t", type=int, nargs="+", default=[160, 640, 2560])
    ap.add_argument("--p0", type=int, default=0, help="initial exponent gap (gap mode only): Y = 3^p0 H + z")
    ap.add_argument("--seed", type=int)
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    if a.mode == "direct" and a.p0:
        ap.error("--p0 is for gap mode")
    res = simulate(a.mode, a.runs, a.z, sorted(a.t), a.seed, a.p0)
    if a.json:
        json.dump(res, sys.stdout, indent=1)
        print()
        return
    print(f"{a.mode}: {a.runs} runs per z, p0 = {a.p0}, seed = {a.seed}")
    print(f"{'t':>9} " + " ".join(f"{'z=' + z:>26}" for z in res["z"]))
    print(f"{'':>9} " + " ".join(f"{'P(tau>t)   sqrt(t)*P':>26}" for _ in res["z"]))
    for i, t in enumerate(sorted(a.t)):
        cells = []
        for z in res["z"]:
            r = res["z"][z][i]
            cells.append(f"{r['P']:.3f}  {r['sqrt_t_P']:6.2f} +- {r['sqrt_t_se']:4.2f}")
        print(f"{t:>9} " + " ".join(f"{c:>26}" for c in cells))


if __name__ == "__main__":
    main()
