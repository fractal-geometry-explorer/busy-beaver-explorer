"""pdsexit: which states can a machine be in when it steps onto a wall, for a whole family of starts?

    python3 pdsexit.py TM --state B --stack 110101010 --far '1(0.*)?' --K 8 [--wall L|R] [--far-then 0|.]
                         [--expect C] [--json out.json] [--lean DIR --ns NAME]

* `--stack`: the cells from the head cell to the wall (head first), a regular expression (`regex.py` syntax);
  the wall comes right after.
* `--far`: the cells after the head on the other side (nearest first), a regular expression, followed by blank
  tape (`--far-then 0`, the default) or by anything (`--far-then .`).
* `--wall R` mirrors the machine, so the wall is on the right and "after the head" means to its left.
* `--K`: how many cells after the head are kept exactly; beyond them the run may see 0 or 1 at every step.

Output: the exit states (the state right after the step onto the wall), whether a halting transition is reachable,
and the automaton size.  With `--expect` the result is re-checked independently from the automaton alone
(`pds.check_closed`).  With `--lean` a Lean certificate is written (`lean.py`): data, chunked `decide +kernel`
closure check, and a theorem about `TM.MR.lrun` (see `tools/lean/TM/PdsExit.lean`).

The answer over-approximates: an exit state not listed is impossible for every start of the family; a listed one
may be spurious (try a larger K).
"""
import argparse
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pds  # noqa: E402
import regex  # noqa: E402


def run(tm, state, stack_rx, far_rx, k, wall='L', far_then='0'):
    m = pds.Machine(tm)
    if wall == 'R':
        m = m.mirror()
    ds = [w[::-1] for w in regex.prefixes(far_rx, k, far_then)]  # pds keeps the nearest cell last
    starts = [(state, ds, regex.stack_edges(stack_rx))]
    rel, events, halts = pds.poststar(m, k, starts)
    exits = sorted(e.split()[1] for e in events if e.startswith('exit '))
    return m, starts, rel, exits, halts


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('tm')
    ap.add_argument('--state', required=True)
    ap.add_argument('--stack', required=True)
    ap.add_argument('--far', default='')
    ap.add_argument('--far-then', default='0', choices=['0', '.'])
    ap.add_argument('--K', type=int, default=8)
    ap.add_argument('--wall', default='L', choices=['L', 'R'])
    ap.add_argument('--expect', default=None, help='allowed exit states, e.g. C or CE; checks the automaton')
    ap.add_argument('--allow-halt', action='store_true', help='with --expect: a reachable halt is not a failure')
    ap.add_argument('--json', default=None)
    ap.add_argument('--lean', default=None, help='directory for the Lean certificate (needs --expect)')
    ap.add_argument('--ns', default='PdsCert', help='Lean namespace of the certificate')
    ap.add_argument('--machine-ns', default=None, help='namespace holding `trans` and `St` (e.g. H103424)')
    ap.add_argument('--chunk', type=int, default=50)
    ap.add_argument('--import', dest='imp', default='Machine', help='the Lean module defining `St` and `trans`')
    a = ap.parse_args(argv)
    m, starts, rel, exits, halts = run(a.tm, a.state, a.stack, a.far, a.K, a.wall, a.far_then)
    nctl = len({(p[1], p[2]) for (p, g, q) in rel if p[0] == 'c'})
    res = {'tm': a.tm, 'wall': a.wall, 'state': a.state, 'stack': a.stack, 'far': a.far, 'far_then': a.far_then,
           'K': a.K, 'exits': exits, 'halt_reachable': bool(halts), 'transitions': len(rel), 'controls': nctl}
    print(f"K={a.K} transitions={len(rel)} controls={nctl} exits={''.join(exits) or '-'} "
          f"halt={'reachable' if halts else 'unreachable'}")
    if a.expect is not None:
        n, bad = pds.check_closed(m, a.K, starts, rel, set(a.expect), a.allow_halt)
        res['check'] = {'checks': n, 'failures': len(bad)}
        print(f'independent check: {n} checks, {len(bad)} failures')
        for b in bad[:10]:
            print('  ', b)
        if bad:
            sys.exit(1)
        if a.lean:
            import lean
            words = pds.nfa_words(starts[0][2])
            if words is None:
                sys.exit('--lean needs a finite --stack language')
            info = lean.write(a.lean, a.ns, a.machine_ns, m, a.K, rel, starts, set(a.expect), a.allow_halt,
                              a.chunk, res, a.imp)
            res['lean'] = info
            print('lean:', info)
    if a.json:
        json.dump(res, open(a.json, 'w'), indent=1)
    return res


if __name__ == '__main__':
    main()
