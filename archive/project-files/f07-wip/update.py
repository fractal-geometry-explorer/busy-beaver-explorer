"""Record the rsim screen results in status.json and README.md of every F07 machine, and write data/rsim_screen.json."""
import json, os, sys
REPO = '/home/user/busy-beaver-explorer'
A2 = '1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---'
SIMP = 'holdouts/%s/py/' % A2
MARK = '## Accelerated run (13 November 2026)'
def mag(x, html=False):
    s = str(x); e = len(s) - 1
    lead = '%s.%s' % (s[0], s[1:3]) if e >= 3 else s
    if e < 3: return s
    if s.strip('0') == '1': return ('10<sup>%d</sup>' if html else '10^%d') % e
    return ('%s&times;10<sup>%d</sup>' if html else '%sx10^%d') % (lead, e)
extra = json.load(open('/tmp/w/extra.json')) if os.path.exists('/tmp/w/extra.json') else {}
allres = []
for m in open('/tmp/w/f07.txt').read().split():
    f = '/tmp/w/scr2/%s.json' % m
    if not os.path.exists(f) or os.path.getsize(f) == 0:
        print('NO RESULT', m); continue
    r = json.loads(open(f).read())
    if r.get('halt') or r.get('error') or any(not c[1] for c in r['checks']):
        print('SPECIAL, not written:', m, r.get('halt') and 'HALT', r.get('error')); continue
    reached = r['reached']; chk = r['checks'][-1][0] if r['checks'] else 0
    if m in extra and extra[m]['reached'] > reached:
        reached = extra[m]['reached']; r = dict(r, jumps=extra[m]['jumps'], sec=extra[m]['sec'])
    jumps = r['jumps']; more = 'more than ' if extra.get(m, {}).get('atleast') else ''
    level = 'heuristic' if jumps else 'trusted'
    allres.append({'machine': m, 'reached_digits': len(str(reached)), 'reached': mag(reached), 'checked_to': chk, 'checks': len(r['checks']),
                   'trip_jumps': jumps, 'seconds': r['sec'], 'halt': False})
    basis = ('Of these steps, the part after the last checkpoint rests on the simulator alone, including %s trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.' % format(jumps, ',')) if jumps else 'No trip-level jump was used in this run, only the shift rules over repeated words (exact by induction, but the program is not verified).'
    def text(html):
        return ('Observed, not proved: the accelerated simulator <code>rsim.py</code> ran %s%s steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at %d checkpoints, the last at %s steps. %s'
                % (more, mag(reached, html), len(r['checks']), mag(chk, html), basis))
    d = os.path.join(REPO, 'holdouts', m)
    sp = json.load(open(os.path.join(d, 'status.json')))
    claim = {'level': level, 'title': 'No halt in the first %s steps of an accelerated run' % mag(reached, True), 'text': text(True),
             'where': '<code>%srsim.py</code>, <code>%srsim_screen.py</code>, <code>holdouts/%s/data/rsim_screen.json</code>' % (SIMP, SIMP, A2) + (', <code>holdouts/%s/data/rsim_longrun.json</code>' % m if more else '')}
    cl = [c for c in sp['claims'] if 'accelerated run' not in c['title']]
    i = next((k for k, c in enumerate(cl) if c['level'] == 'open'), len(cl))
    cl.insert(i, claim); sp['claims'] = cl
    sp['asof'] = 'Status as of 13 November 2026.'
    sp['generated'] = False
    if 'explainer' in sp and 'facts' in sp['explainer']:
        fa = [x for x in sp['explainer']['facts'] if 'accelerated simulator' not in x['text']]
        fa.append({'level': level, 'value': '%s steps' % mag(reached, True), 'text': 'No halt in the accelerated simulator (observed, not proved; checked against direct simulation up to %s steps).' % mag(chk, True)})
        sp['explainer']['facts'] = fa
    json.dump(sp, open(os.path.join(d, 'status.json'), 'w'), indent=1, ensure_ascii=False); open(os.path.join(d, 'status.json'), 'a').write('\n')
    rp = os.path.join(d, 'README.md'); s = open(rp).read()
    if MARK in s:
        a = s.index(MARK); b = s.find('\n## ', a + 5); s = s[:a] + (s[b + 1:] if b >= 0 else '')
    sec = MARK + '\n\n' + text(False).replace('<code>', '`').replace('</code>', '`') + '\n\n```sh\npython3 %srsim_screen.py %s 400\n```\n\n' % (SIMP, m)
    ks = [x for x in (s.find('\n<!-- related machines'), s.find('\n## Pages')) if x >= 0]; k = min(ks) if ks else -1
    s = (s[:k + 1] + sec + s[k + 1:]) if k >= 0 else (s.rstrip('\n') + '\n\n' + sec)
    open(rp, 'w').write(s)
json.dump(allres, open(os.path.join(REPO, 'holdouts', A2, 'data', 'rsim_screen.json'), 'w'), indent=1)
print('written', len(allres))
