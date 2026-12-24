"""How many changes of stage of the real run have a shape that the theorems cover.

usage (from this folder): python3 stage_count.py MACHINE [START [CHANGES]]

Follows the run with stagerun.py from step START (2*10^7) through CHANGES (100) changes of stage and sorts each: with Z
empty it is wide (`stage_wide` or `change_absorbed_event`), narrow (only `stage_narrow`, Narrow.lean) or none.  Changes at a
chain that does not end in a closed R (an open last item or a half-digit item) count as none."""
import sys
from collections import Counter

import narrow_port
import stage_change
import stage_law
import stagerun


class Done(Exception):
    pass


def kind(ev, full, nz):
    us, z, its, l = ev
    if stage_law.evNext(z, its, l) is not None:
        return 'left end'
    if z:
        return 'Z not empty'
    if l[1] is None:
        return 'none'
    items = its + [l]
    wide = all(len(q) >= 2 and len(p) >= 3 for q, p in items)
    if wide and not full and any(2 in x for x in stage_change.phases(items)[1:]):
        return 'wide'       # change_absorbed_event
    if narrow_port.covered([(list(q), list(p)) for q, p in items], full, nz):
        return 'wide' if wide else 'narrow'
    return 'none'


def main(machine, start='20000000', changes='100'):
    _, full, _, nz = narrow_port.MS[machine]
    count = Counter()

    def on_change(ev):
        count.update([kind(ev, full, nz)])
        if sum(count.values()) == int(changes):
            raise Done
    stage_law.ON_CHANGE = on_change
    sys.argv = ['stagerun.py', machine, start, '100000']
    try:
        stagerun.main()
    except Done:
        pass
    print(machine, sum(count.values()), 'changes of stage:', dict(count))


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    main(*sys.argv[1:])
