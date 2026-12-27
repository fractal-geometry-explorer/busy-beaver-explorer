#!/usr/bin/env python3
"""Numerical checks for proofs/CEILING.md (the reachability ceiling).

1. Exact law of tau = |R0|, the number of states reachable from the start state in a halt-free
   random table, from Lemma 3:  tau = min{ j >= 1 : D_{2j} <= j },  where D_m counts the distinct
   values among the start state and m uniform draws from N states.  Dynamic programming, O(N^2).
2. Exact sealed probabilities in the three models (Corollary 2.1) against their limits.
3. The bounds used in the proof: the small-j bound (Lemma 5) and the concentration bound (Theorem 6).
4. A direct simulation that does not use the lemmas: draw tables in each model, find the reachable
   states by breadth-first search with halting transitions removed, and count the sealed machines.

usage: ceiling_check.py [out.csv]     (about 1 minute)
"""
import math, random, sys
import numpy as np

THETA = 0.5
for _ in range(200):
    THETA = 1 - math.exp(-2 * THETA)
GAMMA = 2 * THETA - 1


def tau_law(N):
    """P(tau = j) for j = 1..N, exactly (floating point)."""
    # v[d] = P(D_m = d, not yet stopped); D_0 = 1
    v = np.zeros(N + 2)
    v[1] = 1.0
    d = np.arange(N + 2)
    stay = d / N
    grow = 1 - stay
    law = np.zeros(N + 1)
    for j in range(1, N + 1):
        for _ in range(2):
            w = v * stay
            w[1:] += (v * grow)[:-1]
            v = w
        law[j] = v[: j + 1].sum()      # D_{2j} <= j  (in fact = j)
        v[: j + 1] = 0.0
    return law


def exact_row(N):
    law = tau_law(N)
    j = np.arange(N + 1)
    assert abs(law.sum() - 1) < 1e-9
    mean = (law * j).sum()
    sd = math.sqrt((law * j * j).sum() - mean * mean)
    one = 1 - mean / N
    bb = (law * (N / (N + 1)) ** (2 * j)).sum()
    ind = (law * (4 * N / (4 * N + 1)) ** (2 * j)).sum()
    small = law[: N // 22 + 1].sum()
    return dict(N=N, mean_share=mean / N, sd_times_sqrtN=sd / math.sqrt(N), sealed_one_halt=one,
                sealed_bb_count=bb, sealed_independent=ind, P_tau_le_N_over_22=small,
                N2_times_P_small=small * N * N, law=law)


def simulate(N, samples, model, rng):
    """Share of sealed machines by direct search on the machine's own state graph."""
    sealed = 0
    for _ in range(samples):
        nx = [rng.randrange(N) for _ in range(2 * N)]
        if model == "one":
            nx[rng.randrange(2 * N)] = -1
        else:
            p = 1 / (N + 1) if model == "bb" else 1 / (4 * N + 1)
            for i in range(2 * N):
                if rng.random() < p:
                    nx[i] = -1
        seen = [False] * N
        seen[0] = True
        stack = [0]
        ok = True
        while stack and ok:
            u = stack.pop()
            for i in (2 * u, 2 * u + 1):
                t = nx[i]
                if t < 0:
                    ok = False          # a halting transition on a reachable state
                    break
                if not seen[t]:
                    seen[t] = True
                    stack.append(t)
        sealed += ok
    return sealed / samples


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else None
    print(f"theta = {THETA:.10f}   1 - theta = exp(-2 theta) = {1 - THETA:.10f}   exp(-theta/2) = {math.exp(-THETA / 2):.10f}")
    print(f"gamma = 2 theta - 1 = {GAMMA:.6f}   CLT spread sqrt(e^-2th - (1+2th) e^-4th)/gamma = "
          f"{math.sqrt(math.exp(-2 * THETA) - (1 + 2 * THETA) * math.exp(-4 * THETA)) / GAMMA:.4f}")
    rows = []
    rng = random.Random(20261223)
    print("\nExact (dynamic programming) and simulated sealed shares")
    print("     N  mean|R0|/N  sd*sqrtN  one-halt  (sim)     BB-count (sim)     indep    (sim)     N^2*P(tau<=N/22)")
    for N in (10, 30, 100, 300, 1000, 3000):
        r = exact_row(N)
        S = 40000 if N <= 100 else (8000 if N <= 1000 else 2000)
        sims = {m: simulate(N, S, m, rng) for m in ("one", "bb", "ind")}
        r.update(sim_samples=S, sim_one_halt=sims["one"], sim_bb_count=sims["bb"], sim_independent=sims["ind"])
        # each simulated share must sit within 4.5 standard errors of the exact value
        for key, ex in (("one", r["sealed_one_halt"]), ("bb", r["sealed_bb_count"]), ("ind", r["sealed_independent"])):
            se = math.sqrt(ex * (1 - ex) / S)
            assert abs(sims[key] - ex) < 4.5 * se, (N, key, sims[key], ex, se)
        print(f"{N:6d}  {r['mean_share']:.6f}   {r['sd_times_sqrtN']:.4f}   {r['sealed_one_halt']:.5f}  ({sims['one']:.4f})"
              f"  {r['sealed_bb_count']:.5f}  ({sims['bb']:.4f})  {r['sealed_independent']:.5f}  ({sims['ind']:.4f})"
              f"   {r['N2_times_P_small']:.3f}")
        rows.append(r)

    print("\nLemma 5: P(tau <= N/22) <= 16/N^2 + 1024/N^3 + 58/N^2")
    for r in rows:
        N = r["N"]
        bound = 16 / N**2 + 1024 / N**3 + 58 / N**2
        assert r["P_tau_le_N_over_22"] <= bound + 1e-15, (N, r["P_tau_le_N_over_22"], bound)
        print(f"  N = {N:5d}: exact {r['P_tau_le_N_over_22']:.3e} <= bound {bound:.3e}")

    print("\nTheorem 6: P(|tau/N - theta| > eps) <= 100/N^2 + (N + 2) exp(-eps^2 N / 400)   (N >= 41)")
    for r in rows:
        N = r["N"]
        if N < 41:
            continue
        j = np.arange(N + 1)
        for eps in (0.05, 0.1, 0.2, 0.4):
            exact = r["law"][np.abs(j / N - THETA) > eps].sum()
            bound = 100 / N**2 + (N + 2) * math.exp(-eps * eps * N / 400)
            assert exact <= bound + 1e-15, (N, eps, exact, bound)
        print(f"  N = {N:5d}: holds at eps = 0.05, 0.1, 0.2, 0.4")

    print("\nDistance from the limits (exact values)")
    for r in rows:
        print(f"  N = {r['N']:5d}: one-halt {r['sealed_one_halt'] - (1 - THETA):+.5f}   BB-count {r['sealed_bb_count'] - (1 - THETA):+.5f}"
              f"   independent {r['sealed_independent'] - math.exp(-THETA / 2):+.5f}   N * |mean share - theta| = "
              f"{r['N'] * abs(r['mean_share'] - THETA):.3f}")
    if out:
        keys = [k for k in rows[0] if k != "law"]
        with open(out, "w") as f:
            f.write(",".join(keys) + "\n")
            for r in rows:
                f.write(",".join(f"{r[k]:.8g}" if isinstance(r[k], float) else str(r[k]) for k in keys) + "\n")
        print("wrote", out)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
