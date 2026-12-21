"""Re-apply the 14 December lemma-odds classes to holdouts/one_lemma_away.json if the patch conflicts there.
Sets "odds" only on entries (matched by title) that have none; then run python3 holdouts/one_lemma_board.py.
    python3 /mnt/project-files/lemma-odds-20261214/apply_odds.py REPO"""
import json, os, sys
repo = sys.argv[1]; p = os.path.join(repo, 'holdouts', 'one_lemma_away.json')
m = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'odds_dec14.json')))
raw = open(p).read(); d = json.loads(raw); n = 0
for e in d['entries']:
    if e['title'] in m and not e.get('odds'):
        e['odds'] = m[e['title']]; n += 1
open(p, 'w').write(json.dumps(d, indent=1, ensure_ascii=False) + '\n')
print('set', n, 'of', len(m), '(titles not found or already classed:', sorted(set(m) - {e['title'] for e in d['entries']}), ')')
