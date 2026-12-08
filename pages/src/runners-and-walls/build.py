#!/usr/bin/env python3
"""Build pages/holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/runners-and-walls.html from page.html and
data/nearmiss.json (written by gen/gen.py and gen/outcome.py, see gen/README.md). Standard library only."""
import json, os
here = os.path.dirname(os.path.abspath(__file__))
D = json.load(open(os.path.join(here, 'data', 'nearmiss.json')))
keep = ('run', 'nmstep', 'startstep', 'cycles', 'start', 'nmcell', 'nmcycle', 'full', 'merge', 'nextE', 'short')
data = [{k: d[k] for k in keep} for d in D]
# the prose states these numbers; check them against the data
assert len(data) == 22 and [sum(d['run'] == r for d in data) for r in 'AFD'] == [4, 12, 6]
gaps = [d['nextE'] - d['merge'] for d in data if d['merge'] is not None]
assert len(gaps) == 10
close = [d for d in data if d['merge'] is None and d['short'] == 0]
assert [d['nmstep'] for d in close] == [5192634320]
html = open(os.path.join(here, 'page.html')).read()
html = html.replace('/*NEARMISS_DATA*/', json.dumps(data, separators=(',', ':')))
html = html.replace('/*MERGE_MIN*/', str(min(gaps))).replace('/*MERGE_MAX*/', str(max(gaps)))
out = os.path.join(here, '..', '..', 'holdouts', '1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE', 'runners-and-walls.html')
open(out, 'w').write(html)
print('wrote', os.path.normpath(out), len(html), 'bytes')
