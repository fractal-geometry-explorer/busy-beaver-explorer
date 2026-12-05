"""Summarise batch.py results (results.json files or log lines) into a Markdown table and a JSON file.

usage: python3 report.py OUT.json OUT.md SRC...   (SRC = results.json or log.txt files)
"""
import json, sys


def load(srcs):
    seen = {}
    for f in srcs:
        items = []
        if f.endswith('.json'):
            try:
                items = list(json.load(open(f)).values())
            except Exception:
                continue
        else:
            for l in open(f):
                if l.startswith('{"machine"'):
                    try:
                        items.append(json.loads(l))
                    except Exception:
                        pass
        for d in items:
            seen[(d['machine'], d.get('tool'), d.get('run'))] = d
    return [seen[k] for k in sorted(seen, key=lambda k: (k[0], str(k[1]), str(k[2])))]


def bad(d):
    return len(d.get('mismatch', [])) + len(d.get('direct_mismatch', [])) + d.get('rsim_vs_direct_mismatch', 0)


def fmt(x):
    return '' if x is None else '10^%s' % format(int(x), ',')


def main():
    out_json, out_md, *srcs = sys.argv[1:]
    rows = load(srcs)
    json.dump(rows, open(out_json, 'w'), indent=1)
    n = len(rows)
    nbad = sum(bool(bad(d)) for d in rows)
    pts = sum(d.get('matched', 0) + d.get('direct_matched', 0) for d in rows)
    full = sum(1 for d in rows if d.get('deepest_match_log10') is not None and d.get('engine_log10') is not None
               and d['deepest_match_log10'] >= d['engine_log10'])
    claim_ok = sum(1 for d in rows if d.get('deepest_match_log10') is not None and d.get('claim_log10') is not None
                   and d['deepest_match_log10'] >= d['claim_log10'] - 1)
    some = sum(1 for d in rows if (d.get('matched', 0) + d.get('direct_matched', 0)) > 0)
    deepest = max((d['deepest_match_log10'] for d in rows if d.get('deepest_match_log10') is not None), default=None)
    L = []
    L.append('Runs compared: %d. Runs with any disagreeing point: %d. Points that agree: %d.' % (n, nbad, pts))
    L.append('')
    L.append('- Runs with at least one agreeing point: %d.' % some)
    L.append('- Runs where the Lean simulator matched the engine at the deepest point the engine reached: %d.' % full)
    L.append('- Runs where an agreeing point is within a factor 10 of the claimed depth: %d.' % claim_ok)
    L.append('- Deepest agreeing point: %s steps.' % fmt(deepest))
    L.append('')
    L.append('| Machine | Engine | Run | Claim | Engine reached | Points (Lean / direct) | Deepest agreeing | Disagreeing |')
    L.append('|---|---|---|---|---|---|---|---|')
    for d in rows:
        L.append('| `%s` | %s | %s | %s | %s | %d / %d | %s | %d |' % (
            d['machine'], d.get('tool') or '', '' if d.get('run') is None else d['run'],
            fmt(d.get('claim_log10')), fmt(d.get('engine_log10')),
            d.get('matched', 0), d.get('direct_matched', 0),
            fmt(d.get('deepest_match_log10') if d.get('deepest_match_log10') is not None else d.get('direct_deepest_log10')),
            bad(d)))
    open(out_md, 'w').write('\n'.join(L) + '\n')
    print('\n'.join(L[:8]))


if __name__ == '__main__':
    main()
