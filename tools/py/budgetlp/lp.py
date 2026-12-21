"""A small named-unknown LP/MILP layer over scipy (HiGHS), with an elastic mode that explains infeasibility.

    P = LP()
    P.unknown('a', lo=-20, hi=20, integer=True)
    P.add({'a': 3, 'b': -1}, '>=', 1, tag='rule E1')
    sol = P.solve(minimize={'a': 1})          # dict name -> float, or None
    why = P.explain()                          # rows that must be violated, grouped by tag

The LP is only the search. Callers re-check the rounded answer exactly (see exact.py).
"""
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix


class LP:
    def __init__(self):
        self.names = []
        self.idx = {}
        self.lo, self.hi, self.intg = [], [], []
        self.rows = []  # (dict, sense, rhs, tag)

    def unknown(self, name, lo=None, hi=None, integer=False):
        if name in self.idx:
            return name
        self.idx[name] = len(self.names)
        self.names.append(name)
        self.lo.append(-np.inf if lo is None else lo)
        self.hi.append(np.inf if hi is None else hi)
        self.intg.append(1 if integer else 0)
        return name

    def nonneg(self, name):
        return self.unknown(name, lo=0)

    def add(self, coeffs, sense, rhs, tag=None):
        for k in coeffs:
            if k not in self.idx:
                raise KeyError("unknown %r" % (k,))
        self.rows.append(({k: float(v) for k, v in coeffs.items() if v != 0}, sense, float(rhs), tag))

    def _matrix(self, rows):
        A = lil_matrix((len(rows), len(self.names)))
        lo = np.empty(len(rows))
        hi = np.empty(len(rows))
        for i, (c, s, r, _) in enumerate(rows):
            for k, v in c.items():
                A[i, self.idx[k]] = v
            if s == ">=":
                lo[i], hi[i] = r, np.inf
            elif s == "<=":
                lo[i], hi[i] = -np.inf, r
            else:
                lo[i], hi[i] = r, r
        return A.tocsr(), lo, hi

    def solve(self, minimize=None, time_limit=600, integer=None):
        """Return dict name -> value, or None if infeasible. `integer` overrides the per-unknown flags."""
        n = len(self.names)
        c = np.zeros(n)
        for k, v in (minimize or {}).items():
            c[self.idx[k]] = v
        A, lo, hi = self._matrix(self.rows)
        integ = np.array(self.intg) if integer is None else np.full(n, 1 if integer else 0)
        cons = [LinearConstraint(A, lo, hi)] if self.rows else []
        res = milp(c, constraints=cons, integrality=integ, bounds=Bounds(np.array(self.lo), np.array(self.hi)),
                   options={"time_limit": time_limit, "disp": False})
        self.last = res
        if res.x is None or res.status not in (0, 1):
            return None
        return {k: float(res.x[i]) for k, i in self.idx.items()}

    def explain(self, weight=None, top=25):
        """Elastic LP: allow each row to be violated by s >= 0 at cost weight(tag) (default 1) and minimise the
        total violation. Returns (total, [(tag, violation)], duals) where duals maps tag -> summed |dual| of the
        tag's rows (the Farkas weights of the conflict: which constraints combine into the contradiction)."""
        n = len(self.names)
        rows = self.rows
        m = len(rows)
        # variables: original n, then one slack per row
        c = np.zeros(n + m)
        A = lil_matrix((m, n + m))
        b_ub = np.zeros(m)
        A_eq_rows, b_eq = [], []
        for i, (co, s, r, tag) in enumerate(rows):
            c[n + i] = 1.0 if weight is None else weight(tag)
            sign = -1.0 if s == ">=" else 1.0  # write as sign*(a.x) - s_i <= sign*r
            for k, v in co.items():
                A[i, self.idx[k]] = sign * v
            A[i, n + i] = -1.0
            b_ub[i] = sign * r
            if s == "==":
                A_eq_rows.append(i)
        # equality rows: add the mirrored inequality with the same slack
        extra = lil_matrix((len(A_eq_rows), n + m))
        bx = np.zeros(len(A_eq_rows))
        for j, i in enumerate(A_eq_rows):
            co, s, r, tag = rows[i]
            for k, v in co.items():
                extra[j, self.idx[k]] = -v
            extra[j, n + i] = -1.0
            bx[j] = -r
        from scipy.sparse import vstack
        AU = vstack([A.tocsr(), extra.tocsr()]).tocsr()
        bU = np.concatenate([b_ub, bx])
        bounds = list(zip(self.lo, self.hi)) + [(0, None)] * m
        bounds = [(None if lo == -np.inf else lo, None if hi == np.inf else hi) for lo, hi in bounds]
        res = linprog(c, A_ub=AU, b_ub=bU, bounds=bounds, method="highs")
        if res.status != 0:
            return None
        viol = {}
        for i in range(m):
            s = res.x[n + i]
            if s > 1e-7:
                t = rows[i][3]
                viol[t] = viol.get(t, 0) + s
        duals = {}
        marg = res.ineqlin.marginals
        for i in range(m):
            d = abs(marg[i])
            if d > 1e-9:
                t = rows[i][3]
                duals[t] = duals.get(t, 0) + d
        for j, i in enumerate(A_eq_rows):
            d = abs(marg[m + j])
            if d > 1e-9:
                t = rows[i][3]
                duals[t] = duals.get(t, 0) + d
        vl = sorted(viol.items(), key=lambda kv: -kv[1])[:top]
        return res.fun, vl, duals
