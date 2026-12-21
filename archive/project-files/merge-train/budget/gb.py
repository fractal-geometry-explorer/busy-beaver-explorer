#!/usr/bin/env python3
"""GitHub budget for the merge train (leads-50 item 50).

Limits come from /mnt/project-files/notes/github-automation-limits.md (section 4).

  gb.py push  [git push args...]   guard (>= 5 min since last push, <= 8/hour), git push with backoff, log it
  gb.py api   [gh api args...]     gh api; writes (-X POST/PATCH/PUT/DELETE, or -f/-F fields) are guarded
                                   (>= 5 s apart, < 100/hour) and logged; GETs pass straight through
  gb.py log   KIND [note]          record something done another way (KIND: push, api_write, merge, pr_open, comment)
  gb.py guard push|api_write       exit 1 and print the wait if the next one would break the budget
  gb.py report [--days N] [--no-fetch]
                                   per-day table: local ledger + what GitHub itself saw (Actions runs, Pages
                                   deploys, PRs opened/merged, distinct pushed commits). Writes budget/REPORT.md.

Ledger: budget/ledger.jsonl (one JSON object per line: ts, kind, repo, note, rc).
Only the merge-train thread pushes; other threads should not need this tool.
"""
import sys, os, json, time, subprocess, datetime as dt, collections

HERE = os.path.dirname(os.path.abspath(__file__))
LEDGER = os.path.join(HERE, 'ledger.jsonl')
REPORT = os.path.join(HERE, 'REPORT.md')
REPO = os.environ.get('GB_REPO', 'fractal-geometry-explorer/busy-beaver-explorer')

# Our own budget (limits note, section 4) and GitHub's published numbers.
PUSH_GAP_S = 300          # at most about one push every 5 minutes
PUSH_PER_HOUR = 8         # leaves slack under 12/h implied by the 5-min gap; GitHub recommends <= 6/min
WRITE_GAP_S = 5           # API writes one at a time, a few seconds apart (GitHub: >= 1 s)
WRITES_PER_HOUR = 100     # our target; GitHub secondary limit is 500/h content-creating, 80/min
MERGES_PER_HOUR = 4       # "a few PRs per hour"; GitHub recommends <= 1 merge/min
PAGES_PER_HOUR = 10       # Pages soft limit (branch builds); we keep Actions deploys under it too
PAGES_PER_DAY_TARGET = 24

WRITE_METHODS = {'POST', 'PATCH', 'PUT', 'DELETE'}


def now():
    return dt.datetime.now(dt.timezone.utc)


def iso(t):
    return t.strftime('%Y-%m-%dT%H:%M:%SZ')


def parse(s):
    return dt.datetime.strptime(s, '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=dt.timezone.utc)


def read_ledger():
    out = []
    if os.path.exists(LEDGER):
        for line in open(LEDGER):
            line = line.strip()
            if line:
                try:
                    out.append(json.loads(line))
                except ValueError:
                    pass
    return out


def append(kind, note='', rc=0, repo=REPO):
    rec = {'ts': iso(now()), 'kind': kind, 'repo': repo, 'note': note[:300], 'rc': rc}
    with open(LEDGER, 'a') as f:
        f.write(json.dumps(rec) + '\n')
        f.flush()
        os.fsync(f.fileno())
    return rec


def wait_needed(kind):
    """Seconds to wait before another `kind`, with the reason (0 if fine)."""
    t = now()
    recs = [r for r in read_ledger() if r['kind'] == kind and r.get('rc', 0) == 0]
    times = sorted(parse(r['ts']) for r in recs)
    gap, per_hour = (PUSH_GAP_S, PUSH_PER_HOUR) if kind == 'push' else (WRITE_GAP_S, WRITES_PER_HOUR)
    if kind == 'merge':
        gap, per_hour = 60, MERGES_PER_HOUR
    if times:
        since = (t - times[-1]).total_seconds()
        if since < gap:
            return gap - since, f'last {kind} {int(since)} s ago (gap {gap} s)'
    hour = [x for x in times if (t - x).total_seconds() < 3600]
    if len(hour) >= per_hour:
        w = 3600 - (t - hour[0]).total_seconds()
        return w, f'{len(hour)} {kind}s in the last hour (cap {per_hour})'
    return 0, ''


def cmd_guard(kind):
    w, why = wait_needed(kind)
    if w > 0:
        print(f'WAIT {int(w) + 1} s: {why}')
        return 1
    print('ok')
    return 0


def cmd_push(args):
    w, why = wait_needed('push')
    if w > 0:
        print(f'REFUSED: wait {int(w) + 1} s ({why}). Batch more work into this push instead.')
        return 1
    rc = 1
    for attempt in range(4):
        p = subprocess.run(['git', 'push'] + args, capture_output=True, text=True)
        sys.stdout.write(p.stdout); sys.stderr.write(p.stderr)
        rc = p.returncode
        transient = any(s in p.stderr for s in ('Could not resolve', 'Connection', 'RPC failed', 'timed out', 'unexpected disconnect', 'early EOF', '502', '503'))
        if rc == 0 or not transient:
            break
        time.sleep(2 ** (attempt + 1))
    branch = subprocess.run(['git', 'rev-parse', '--abbrev-ref', 'HEAD'], capture_output=True, text=True).stdout.strip()
    append('push', note=' '.join(args) or branch, rc=rc)
    return rc


def is_write(args):
    m = 'GET'
    for i, a in enumerate(args):
        if a in ('-X', '--method') and i + 1 < len(args):
            m = args[i + 1].upper()
        elif a.startswith('--method='):
            m = a.split('=', 1)[1].upper()
    has_fields = any(a in ('-f', '-F', '--field', '--raw-field', '--input') for a in args)
    if m == 'GET' and has_fields and not any(a in ('-X', '--method') or a.startswith('--method=') for a in args):
        m = 'POST'  # gh api defaults to POST when fields are given
    return m in WRITE_METHODS, m


def cmd_api(args):
    w_, m = is_write(args)
    if not w_:
        return subprocess.run(['gh', 'api'] + args).returncode
    endpoint = next((a for a in args if not a.startswith('-') and '/' in a), '?')
    w, why = wait_needed('api_write')
    if endpoint.rstrip('/').endswith('/merge'):
        wm, whym = wait_needed('merge')
        if wm > w:
            w, why = wm, whym
    if 0 < w <= WRITE_GAP_S + 1:
        time.sleep(w)  # short spacing: just wait
    elif w > 0:
        print(f'REFUSED: wait {int(w) + 1} s ({why}).')
        return 1
    rc = 1
    for attempt in range(4):
        p = subprocess.run(['gh', 'api', '-i'] + args, capture_output=True, text=True)
        head, _, body = p.stdout.partition('\r\n\r\n') if '\r\n\r\n' in p.stdout else p.stdout.partition('\n\n')
        sys.stdout.write(body); sys.stderr.write(p.stderr)
        rc = p.returncode
        retry_after = None
        for line in head.splitlines():
            if line.lower().startswith('retry-after:'):
                try:
                    retry_after = int(line.split(':', 1)[1].strip())
                except ValueError:
                    pass
        limited = retry_after is not None or 'secondary rate limit' in (p.stdout + p.stderr).lower()
        if rc == 0 or not limited:
            break
        time.sleep(max(retry_after or 0, 60 * 2 ** attempt))
    kind = 'merge' if endpoint.rstrip('/').endswith('/merge') else 'api_write'
    append(kind, note=f'{m} {endpoint}', rc=rc)
    if kind == 'merge':
        append('api_write', note=f'{m} {endpoint}', rc=rc)
    return rc


# ---------------------------------------------------------------- report

def gh_get(path):
    p = subprocess.run(['gh', 'api', path], capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(p.stderr.strip()[:200])
    return json.loads(p.stdout)


def fetch_github(since):
    """What GitHub saw since `since` (date). Read-only GETs, paged by hand."""
    runs, page = [], 1
    while page <= 20:
        d = gh_get(f'repos/{REPO}/actions/runs?per_page=100&page={page}&created=>={since}')
        runs += d['workflow_runs']
        if len(d['workflow_runs']) < 100:
            break
        page += 1
    pulls, page = [], 1
    while page <= 10:
        d = gh_get(f'repos/{REPO}/pulls?state=all&sort=created&direction=desc&per_page=100&page={page}')
        pulls += d
        if not d or d[-1]['created_at'][:10] < since:
            break
        page += 1
    return runs, pulls


def max_per_hour(times):
    times = sorted(times)
    best, j = 0, 0
    for i, t in enumerate(times):
        while (t - times[j]).total_seconds() >= 3600:
            j += 1
        best = max(best, i - j + 1)
    return best


def cmd_report(args):
    days = 3
    fetch = True
    if '--days' in args:
        days = int(args[args.index('--days') + 1])
    if '--no-fetch' in args:
        fetch = False
    since = (now() - dt.timedelta(days=days - 1)).strftime('%Y-%m-%d')
    dates = [(now() - dt.timedelta(days=k)).strftime('%Y-%m-%d') for k in range(days - 1, -1, -1)]

    led = [r for r in read_ledger() if r['ts'][:10] >= since]
    L = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in led:
        L[r['ts'][:10]][r['kind']].append(parse(r['ts']))

    G = collections.defaultdict(lambda: collections.defaultdict(list))
    err = ''
    if fetch:
        try:
            runs, pulls = fetch_github(since)
            seen = set()
            for r in runs:
                t = parse(r['created_at']); d = r['created_at'][:10]
                G[d]['runs'].append(t)
                if r['name'] == 'Pages':
                    G[d]['pages'].append(t)
                key = (r['head_branch'], r['head_sha'])
                if key not in seen:
                    seen.add(key)
                    if r['event'] == 'push' and r['head_branch'] == 'main':
                        G[d]['main_updates'].append(t)
                    elif r['event'] in ('push', 'pull_request'):
                        G[d]['branch_pushes'].append(t)
            for p in pulls:
                if p['created_at'][:10] >= since:
                    G[p['created_at'][:10]]['pr_open'].append(parse(p['created_at']))
                if p.get('merged_at') and p['merged_at'][:10] >= since:
                    G[p['merged_at'][:10]]['pr_merged'].append(parse(p['merged_at']))
        except Exception as e:  # report what we have
            err = f'GitHub fetch failed: {e}'

    def cell(lst, cap_h=None):
        n = len(lst)
        if not n:
            return '0'
        h = max_per_hour(lst)
        flag = ' **!**' if cap_h is not None and h > cap_h else ''
        return f'{n} (max {h}/h){flag}'

    out = [f'# Merge-train GitHub budget, {REPO}', '',
           f'Generated {iso(now())} by merge-train/budget/gb.py report. Limits: notes/github-automation-limits.md.',
           'Each cell is the day total and the busiest rolling hour. **!** marks an hour over our budget.', '',
           '## Logged by the merge train (budget/ledger.jsonl)', '',
           f'| day (UTC) | pushes (cap 1 per 5 min, {PUSH_PER_HOUR}/h) | API writes (cap {WRITES_PER_HOUR}/h) | merges (cap {MERGES_PER_HOUR}/h) | failed |',
           '|---|---|---|---|---|']
    for d in dates:
        k = L[d]
        failed = sum(1 for r in led if r['ts'][:10] == d and r.get('rc', 0) != 0)
        out.append(f"| {d} | {cell(k['push'], PUSH_PER_HOUR)} | {cell(k['api_write'], WRITES_PER_HOUR)} | {cell(k['merge'], MERGES_PER_HOUR)} | {failed} |")
    # tightest push gap
    pt = sorted(t for d in dates for t in L[d]['push'])
    if len(pt) > 1:
        g = min((b - a).total_seconds() for a, b in zip(pt, pt[1:]))
        out += ['', f'Shortest gap between logged pushes: {int(g)} s' + (' **(under 5 min)**' if g < PUSH_GAP_S else '') + '.']
    if fetch:
        out += ['', '## Seen by GitHub (all threads, not only the merge train)', '']
        if err:
            out.append(err)
        else:
            out += [f'| day (UTC) | pushes to PR branches (distinct commits CI ran on) | PRs opened | PRs merged (cap {MERGES_PER_HOUR}/h) | main updates | Actions runs | Pages runs (cap {PAGES_PER_HOUR}/h, {PAGES_PER_DAY_TARGET}/day) |',
                    '|---|---|---|---|---|---|---|']
            for d in dates:
                k = G[d]
                pages = cell(k['pages'], PAGES_PER_HOUR)
                if len(k['pages']) > PAGES_PER_DAY_TARGET:
                    pages += ' **day!**'
                out.append(f"| {d} | {cell(k['branch_pushes'], PUSH_PER_HOUR)} | {cell(k['pr_open'])} | {cell(k['pr_merged'], MERGES_PER_HOUR)} | {cell(k['main_updates'])} | {cell(k['runs'])} | {pages} |")
            out += ['', 'Pushes that no workflow ran on (for example to branches without a PR) are not visible here; '
                    'the ledger above is the record for those. API writes other than PR open and merge are only in the ledger.']
    txt = '\n'.join(out) + '\n'
    open(REPORT, 'w').write(txt)
    print(txt)
    return 0


def main():
    if len(sys.argv) < 2:
        print(__doc__); return 2
    c, a = sys.argv[1], sys.argv[2:]
    if c == 'push':
        return cmd_push(a)
    if c == 'api':
        return cmd_api(a)
    if c == 'log':
        append(a[0], ' '.join(a[1:])); print('logged', a[0]); return 0
    if c == 'guard':
        return cmd_guard(a[0] if a else 'push')
    if c == 'report':
        return cmd_report(a)
    print(__doc__); return 2


if __name__ == '__main__':
    sys.exit(main())
