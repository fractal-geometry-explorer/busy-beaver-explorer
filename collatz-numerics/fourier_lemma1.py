"""Numerical checks of the Fourier step of Lemma 1 in the Collatz L-hardness draft (collatz_logspace.pdf, Section 3).

The draft takes t steps, N = 2^(t+1), P = 2^(t-1), and the parity function

    f(x) = (-1)^(T^t(x) mod 2)  on Z/NZ,     fhat(h) = N^-1 sum_x f(x) exp(-2 pi i h x / N),

and uses four facts about it.  This script checks each one exactly (by FFT) for small t:

  1. f(x + N/2) = -f(x), so fhat vanishes on even frequencies; sum |fhat|^2 = 1 (Parseval).
  2. Low-frequency concentration: the mass of fhat on odd |h| <= N / 2^j tends to 1 as t grows with j fixed (the draft
     needs 0.99 on |h| <= N / w^16 once t = K log2 w).  It grows slowly; that is why K is a huge constant.
  3. The order of 3 modulo N is P, and nu2(3^d - 1) = 1 for odd d, 2 + nu2(d) for even d.
  4. Dilation: for a band B of odd frequencies, the mass of fhat on 3^d B averaged over d in Z/PZ is at most |B| / P,
     so the "exceptional" exponents E = {d : mass on 3^d B > theta} have density at most |B| / (P theta) (Markov).
     Since f is real and B = -B, and the odd residues split into the two orbits <3> and -<3>, the average is in fact
     exactly |B| / (2P): the draft's bound is loose by a factor of 2.  The script prints the average over all d, the
     maximum, and the density of E against the Markov bound.

usage: python3 collatz-numerics/fourier_lemma1.py [--t 10-20] [--band 4 7 10] [--theta 0.05] [--dil-tmax 16]
"""

from __future__ import annotations

import argparse
import sys

import numpy as np


def parity_function(t: int) -> np.ndarray:
    """f(x) = (-1)^(T^t(x) mod 2) for x = 0 .. 2^(t+1) - 1, as float64."""
    N = 1 << (t + 1)
    x = np.arange(N, dtype=np.int64)  # values stay below (3/2)^t * N, far inside int64 for t <= 30
    for _ in range(t):
        odd = x & 1
        x = np.where(odd == 1, (3 * x + 1) >> 1, x >> 1)
    return (1 - 2 * (x & 1)).astype(np.float64)


def spectrum(f: np.ndarray) -> np.ndarray:
    """|fhat(h)|^2 for h = 0 .. N - 1 (h and h - N are the same frequency)."""
    F = np.fft.fft(f) / len(f)
    return (F.real ** 2 + F.imag ** 2)


def signed(N: int) -> np.ndarray:
    h = np.arange(N, dtype=np.int64)
    return np.where(h >= N // 2, h - N, h)


def band(N: int, j: int) -> np.ndarray:
    """Odd frequencies h (as residues mod N) with |h| <= N / 2^j."""
    hs = signed(N)
    return np.nonzero((hs & 1).astype(bool) & (np.abs(hs) <= N >> j))[0].astype(np.int64)


def nu2(n: int) -> int:
    return (n & -n).bit_length() - 1


def check_valuations(dmax: int = 2000) -> bool:
    ok = True
    for d in range(1, dmax + 1):
        want = 1 if d & 1 else 2 + nu2(d)
        ok &= nu2(3 ** d - 1) == want
    return ok


def order_of_3(N: int) -> int:
    k, y = 1, 3 % N
    while y != 1:
        y = y * 3 % N
        k += 1
    return k


def dilation_masses(power: np.ndarray, B: np.ndarray, P: int) -> np.ndarray:
    """mass(d) = sum_{h in B} |fhat(3^d h mod N)|^2 for every d = 0 .. P - 1."""
    N = len(power)
    out = np.empty(P)
    cur = B.copy()  # 3^d B mod N
    for d in range(P):
        out[d] = power[cur].sum()
        cur = (3 * cur) % N
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--t", default="10-20", help="range lo-hi of step counts")
    ap.add_argument("--band", type=int, nargs="+", default=[4, 7, 10], help="j for the bands |h| <= N / 2^j")
    ap.add_argument("--theta", type=float, default=0.05, help="threshold defining E in the dilation test")
    ap.add_argument("--dil-tmax", type=int, default=16, help="largest t for the dilation test (cost P * |B|)")
    a = ap.parse_args(argv)
    lo, hi = (int(v) for v in a.t.split("-"))
    failures = 0

    vals = check_valuations()
    print(f"nu2(3^d - 1) = 1 (d odd), 2 + nu2(d) (d even) for d <= 2000: {'ok' if vals else 'FAIL'}")
    failures += not vals

    print("\n1-2. symmetry, Parseval, low-frequency mass on odd |h| <= N/2^j")
    print(f"{'t':>3} {'N':>8} {'f(x+N/2)=-f(x)':>15} {'sum|f^|^2':>10} {'even mass':>10} "
          + " ".join(f"{'j=' + str(j):>8}" for j in a.band))
    spectra = {}
    for t in range(lo, hi + 1):
        f = parity_function(t)
        N = len(f)
        anti = bool(np.all(f[N // 2:] == -f[: N // 2]))
        pw = spectrum(f)
        spectra[t] = pw
        even = pw[0::2].sum()
        tot = pw.sum()
        masses = [pw[band(N, j)].sum() for j in a.band]
        ok = anti and abs(tot - 1) < 1e-9 and even < 1e-20
        failures += not ok
        print(f"{t:>3} {N:>8} {str(anti):>15} {tot:>10.6f} {even:>10.1e} " + " ".join(f"{m:>8.4f}" for m in masses))

    print("\n3-4. dilation by powers of 3 (theta = %.3g)" % a.theta)
    print(f"{'t':>3} {'j':>2} {'ord3':>6} {'|B|':>6} {'|B|/P':>8} {'mean_d':>9} {'|B|/2P':>9} {'max_d':>8} "
          f"{'|E|/P':>8} {'Markov':>8}")
    for t in range(lo, min(hi, a.dil_tmax) + 1):
        pw = spectra[t]
        N = len(pw)
        P = 1 << (t - 1)
        o3 = order_of_3(N)
        failures += o3 != P
        for j in a.band:
            B = band(N, j)
            m = dilation_masses(pw, B, P)
            mean = m.mean()
            exact = len(B) / (2 * P)
            dens = float((m > a.theta).mean())
            markov = len(B) / P / a.theta
            ok = abs(mean - exact) < 1e-9 and mean <= len(B) / P and dens <= markov
            failures += not ok
            print(f"{t:>3} {j:>2} {o3:>6} {len(B):>6} {len(B) / P:>8.4f} {mean:>9.5f} {exact:>9.5f} {m.max():>8.4f} "
                  f"{dens:>8.4f} {markov:>8.4f}")

    print("\nall checks passed" if not failures else f"\n{failures} checks FAILED")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
