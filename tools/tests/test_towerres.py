"""towerres.py against exact integers: random expressions (+, *, -, //, b^x) and two-level exponent towers must
give the same residues as Python's exact arithmetic, every size bound must be a lower bound, and the level driver
must restart with more precision when a level asks for a residue that is no longer known.

    python3 tools/tests/test_towerres.py [N]
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'py'))
from bbtools import towerres as T  # noqa: E402


def driver_restarts():
    def step(i, x):
        big = (x * 3 + 1).powof(2)
        return big.sub(big.mod(27)).floordiv(27) + x.mod(4)
    msgs = []
    _, prec = T.levels(step, T.TNum.of(5), 8, prec={2: 8, 3: 8},
                       log=lambda i, x: msgs.append(x) if i < 0 else None)
    assert prec == {2: 16, 3: 16} and len(msgs) == 1, (prec, msgs)


if __name__ == "__main__":
    T.selftest(int(sys.argv[1]) if len(sys.argv) > 1 else 3000)
    driver_restarts()
    print("towerres: the level driver restarts with more precision when it runs out")
