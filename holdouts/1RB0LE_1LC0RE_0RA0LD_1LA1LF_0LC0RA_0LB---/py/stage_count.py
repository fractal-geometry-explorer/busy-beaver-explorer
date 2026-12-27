"""How many changes of stage of the real run have a shape that the theorems cover.

usage (from this folder): python3 stage_count.py MACHINE [START [CHANGES]]

Follows the run with stagerun.py from step START (2*10^7) through CHANGES (100) changes of stage and sorts each by the
first theorem that covers it: wide (`stage_wide` or `change_absorbed_event`), narrow (`stage_narrow`), stage_z (Z not
empty, StageZ.lean), short (`stage_short`, `stage_short0`, Short.lean), merged
(`stage_merged`, Merged.lean) or none.  Changes at a chain that does not end in a
closed R (an open last item or a half-digit item) count as none.  For 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE--- and
_0LB---, where Z is never empty, the run is followed from blank tape with wordchain.py and START is not used."""
import sys
from collections import Counter

import merged_port
import narrow_port
import short_port
import stage_change
import stage_law
import stagerun
import wordchain


# the real runs of these two keep the layout of wordchain.py
ERAS = {narrow_port.A + '0LE---', narrow_port.A + '0LB---'}


class Done(Exception):
    pass


def shape(machine, items, z):
    """Which theorem covers a change of stage on this closed chain with Z = 1^z."""
    _, full, _, nz = narrow_port.MS[machine]
    items = [(list(q), list(p)) for q, p in items]
    wide = all(len(q) >= 2 and len(p) >= 3 for q, p in items)
    if wide and not full and any(2 in x for x in stage_change.phases(items)[1:]):
        return 'wide'       # change_absorbed_event, for every Z of ones
    if narrow_port.covered(items, full, nz, z):
        return 'stage_z' if z else 'wide' if wide else 'narrow'
    if short_port.returned(machine, items, z):
        return 'short'
    return 'merged' if machine in merged_port.T and merged_port.Fn(machine).ok(z, tuple(items), nz) else 'none'


def kind(machine, ev):
    us, z, its, l = ev
    if stage_law.evNext(z, its, l) is not None:
        return 'left end'
    if l[1] is None:
        return 'none'
    return shape(machine, its + [l], len(z))


def eras(machine, changes):
    """The changes of era of a machine in the layout of wordchain.py (base-3 N on the left, Z not empty), from blank tape."""
    count = Counter()
    sim = wordchain.Sim(wordchain.ptab(machine))
    while sum(count.values()) < changes:
        n, nw, tok = sim.run_to_event(10 ** 9)[0]
        words = wordchain.parse_words(tok)
        if words is None:
            continue
        j, last = wordchain.jump(words)
        if not j:
            continue
        items = list(zip(last[1::2], last[2::2]))
        assert all(last[0])
        count[shape(machine, items, len(last[0]))] += 1
        sim.load(wordchain.tape_left(*wordchain.add_n(n, nw, j)), wordchain.tape_right(last))
    print(machine, changes, 'changes of era from blank tape:', dict(count))


def main(machine, start='20000000', changes='100'):
    if machine in ERAS:
        return eras(machine, int(changes))
    count = Counter()

    def on_change(ev):
        count.update([kind(machine, ev)])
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
