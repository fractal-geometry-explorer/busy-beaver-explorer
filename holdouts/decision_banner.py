"""Put a one-line decision note under the title of each decided holdout's README.

Many READMEs were written while the machine was open and still begin by saying so.  The current state is in status.json
("decision", "decision_level"); this script copies it to the top of the README, so that a reader does not take a
settled machine for an open one.  Rerunning is safe: an existing note is replaced, and removed if the machine is open.

    python3 holdouts/decision_banner.py           write the notes
    python3 holdouts/decision_banner.py --check   list READMEs whose note is missing or out of date (exit 1 if any)
"""
import glob, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MARK = '<!-- decision note: written by holdouts/decision_banner.py -->'
WHAT = {'nonhalting': 'it never halts', 'halts': 'it halts'}
HOW = {'outside': ', by a proof made outside this repository', 'trusted': ', by a trusted computation, not a kernel proof',
       'native': ', by a Lean proof that uses native_decide', 'coq': ', by a Coq proof', 'kernel': ', by a Lean proof'}


def note(d):
    if d.get('decision') not in WHAT:
        return ''
    return ('%s\n> **Decided: %s**%s. Text below may date from before the decision and call the machine open. '
            'The details are in [`status.json`](status.json).\n\n' % (MARK, WHAT[d['decision']], HOW.get(d.get('decision_level'), '')))


def main():
    bad = []
    for p in sorted(glob.glob(os.path.join(HERE, '*', 'status.json'))):
        f = os.path.join(os.path.dirname(p), 'README.md')
        if not os.path.exists(f):
            continue
        old = open(f, encoding='utf-8').read(); n = note(json.load(open(p, encoding='utf-8')))
        t = re.sub(re.escape(MARK) + r'\n>[^\n]*\n\n', '', old)
        if n:
            i = t.index('\n') + 1            # after the title line
            while t[i:i + 1] == '\n':
                i += 1
            t = t[:i] + n + t[i:]
        if t != old:
            bad.append(os.path.basename(os.path.dirname(p)))
            if '--check' not in sys.argv:
                open(f, 'w', encoding='utf-8').write(t)
    print(len(bad), 'READMEs', 'out of date' if '--check' in sys.argv else 'changed')
    if '--check' in sys.argv and bad:
        print('\n'.join(bad)); sys.exit(1)


if __name__ == '__main__':
    main()
