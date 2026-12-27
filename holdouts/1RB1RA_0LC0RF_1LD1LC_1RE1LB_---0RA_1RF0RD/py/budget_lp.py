"""Is there a budget that proves the run of ones outgrows W?

A budget gives every piece of K cells of W a price of at least 1.  If no visit ever raised the total price of W by more
than 1, W would grow by at most one cell a visit, up to a constant, while a visit adds a one to the run: the run could
never be used up.  This script asks, on the visits of the real run, for the smallest possible "largest raise per visit"
over all prices (a linear program, HiGHS in floating point).  A value above 1 means no such budget exists for pieces
of K cells: the recorded visits already rule it out.

usage: python3 budget_lp.py K VISITS     (needs numpy and scipy; compiles ../c/visits.c)
"""
import os
import subprocess
import sys
import tempfile

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))


def visits(K, n):
    """One row per visit: the change of the count of each K-cell piece."""
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "visits")
        subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(HERE, "..", "c", "visits.c")], check=True)
        raw = subprocess.run([exe, str(K), str(n)], stdout=subprocess.PIPE, check=True).stdout
    b = np.frombuffer(raw, dtype=np.int32)
    values = b.tolist()
    heads, i = [], 0
    while i < len(values):
        heads.append(i)
        i += 1 + 2 * values[i]
    heads = np.array(heads)
    ptr = np.concatenate([[0], np.cumsum(b[heads])])
    keep = np.ones(len(b), bool)
    keep[heads] = False
    pairs = b[keep].reshape(-1, 2)
    return sp.csr_matrix((pairs[:, 1].astype(float), pairs[:, 0], ptr), shape=(len(heads), 1 << K))


def distinct(M):
    key = M @ np.random.RandomState(1).rand(M.shape[1])
    return M[np.unique(np.round(key, 9), return_index=True)[1]]


def smallest_raise(M):
    """min over prices >= 1 of the largest raise in a visit; rows are added as they are violated."""
    n = M.shape[1]
    price, t, active = np.ones(n), -np.inf, np.array([], dtype=int)
    cost = np.full(n + 1, 1e-9)
    cost[-1] = 1
    while True:
        raises = M @ price
        bad = np.where(raises > t + 1e-6)[0]
        if len(bad) == 0:
            return t
        active = np.union1d(active, bad[np.argsort(-raises[bad])][:500])
        A = sp.hstack([M[active], sp.csr_matrix(-np.ones((len(active), 1)))]).tocsr()
        s = linprog(cost, A_ub=A, b_ub=np.zeros(len(active)), bounds=[(1, None)] * n + [(0, None)],
                    method="highs-ds")
        if s.status != 0:
            raise SystemExit("LP failed: " + s.message)
        price, t = s.x[:-1], s.x[-1]


if __name__ == "__main__":
    K, n = int(sys.argv[1]), int(sys.argv[2])
    M = distinct(visits(K, n))
    print("K = %d, %d visits (%d different): smallest possible largest raise per visit %.3f; a proof needs at most 1"
          % (K, n, M.shape[0], smallest_raise(M)))
