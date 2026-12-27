"""Exact small-N table and the comparison with the sampled runs.
usage: compare.py out2.txt out3.txt out4.txt out5.txt   (each argument: one file, or a directory of task files)
Writes ../results/small_n_exact.csv and prints a Markdown table."""
import csv, glob, os, sys
from fractions import Fraction as F
from shares import load, models, mean_used

rows = []
for arg in sys.argv[1:]:
    paths = sorted(glob.glob(os.path.join(arg, 'task_*.txt'))) if os.path.isdir(arg) else [arg]
    N, cnt, hl, meta = load(paths)
    # 'proved' (non-halting by a closed set, N = 5 only) and 'other' (non-halting by the step bound) are one class here
    merged = {}
    for (c, k), m in cnt.items():
        c = 'other' if c == 'proved' else c
        merged[(c, k)] = merged.get((c, k), 0) + m
    out, counts = models(N, merged)
    tot = (4 * N + 4) ** (2 * N)
    assert sum(counts.values()) == tot
    eu, dist = mean_used(N, merged)
    assert sum(dist.values()) == 1
    # the coupling identity, checked exactly: halting share from the halt-free machines' table use alone
    assert out['one_halt']['halt'] == eu / (2 * N)
    assert out['busy_beaver']['halt'] == sum(w * (1 - F(N, N + 1) ** k) for k, w in dist.items())
    assert out['independent']['halt'] == sum(w * (1 - F(4 * N, 4 * N + 1) ** k) for k, w in dist.items())
    maxh = max(int(l.split('time=')[1].split()[0]) for l in meta if 'longest halting time' in l)
    for mname in ('one_halt', 'busy_beaver', 'independent'):
        d = out[mname]
        rows.append(dict(N=N, model=mname, halt=float(d['halt']), cycler=float(d['cycler']), translated_cycler=float(d['translated']),
                         other_nonhalting=float(d['other']), mean_table_share_used=float(eu / (2 * N)), longest_halting_time=maxh,
                         machines_busy_beaver_count=tot, halting_machines_busy_beaver_count=counts['halt'],
                         halt_exact=str(d['halt'])))
    print(f'N={N}: {tot} machines, {counts["halt"]} halt, longest halting time {maxh}; coupling identity holds exactly in all three models')

here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, '..', 'results', 'small_n_exact.csv'), 'w', newline='') as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
for mname in ('one_halt', 'busy_beaver', 'independent'):
    print(f'\n{mname}\n| N | halts | cycler | translated cycler | other non-halting |\n|---|---|---|---|---|')
    for r in rows:
        if r['model'] == mname:
            print(f"| {r['N']} | {100*r['halt']:.3f}% | {100*r['cycler']:.3f}% | {100*r['translated_cycler']:.3f}% | {100*r['other_nonhalting']:.4f}% |")
