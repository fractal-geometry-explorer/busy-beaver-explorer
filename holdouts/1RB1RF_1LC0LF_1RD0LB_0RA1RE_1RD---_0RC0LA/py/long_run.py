#!/usr/bin/env python3
"""The third epoch of both starts in Lean's kernel, in pieces of 100 jumps (lean/Jump.lean, lean/Long.lean); 27 December 2026.

    python3 long_run.py A|E [JOBS]    # writes LongA*.lean into a new folder under /tmp and checks them, about 8 CPU minutes for A, 4 for E

Lean itself computes the states between the pieces; every piece is then a theorem of its own (`decide +kernel`), and the last file puts
them together: no halt for more than 2^66 (A) or 2^53 (E) steps, for both machines with that start. Run lean/check.sh first.
"""
import concurrent.futures, os, re, subprocess, sys, tempfile, time

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean')
SH = '''import Long
open U89727.Jump
def sh (s : Stt) : String :=
  let l (g : RL) := "[" ++ ", ".intercalate (g.map fun x => s!"({x.1}, {x.2.1}, {x.2.2})") ++ "]"
  s!"⟨{l s.g}, [{", ".intercalate (s.pre.map toString)}], {l s.o}⟩"
partial def chain (s : Stt) : IO Unit := do
  IO.println s!"S {sh s}"
  let r := runJ 100 s 0
  IO.println s!"N {r.2.1} {r.2.2}"
  if r.2.2 = 0 then chain r.1 else IO.println s!"S {sh r.1}"
#eval chain (nxt %s2)
'''
HEAD = 'import %s\nnamespace U89727.Jump\nopen TM U89727\nset_option maxRecDepth 100000\n'


def main(X, jobs):
    d = tempfile.mkdtemp(prefix='long%s-' % X); t0 = time.time()
    lib = os.environ.get('LEANLIB') or subprocess.run(['lean', '--print-libdir'], capture_output=True, text=True).stdout.strip()
    env = dict(os.environ, LEAN_PATH=':'.join([lib, os.path.join(LEAN, '../../../tools/lean/out'), os.path.join(LEAN, 'out'), d]))

    def lean(name, text):
        open(os.path.join(d, name + '.lean'), 'w').write(text)
        r = subprocess.run(['lean', '-o', name + '.olean', name + '.lean'], cwd=d, env=env, capture_output=True, text=True)
        if r.returncode or 'sorry' in r.stdout:
            sys.exit('%s failed\n%s' % (name, (r.stdout + r.stderr)[:2000]))
        return r.stdout

    out = lean('Chain', SH % X).split('\n')
    S = [l[2:] for l in out if l.startswith('S ')]; N = [tuple(map(int, l[2:].split())) for l in out if l.startswith('N ')]
    k = len(N); P = 'Long' + X
    lean(P, HEAD % 'Long' + ''.join('def %s%d : Stt := %s\n' % (P, i, s) for i, s in enumerate(S)) + 'end U89727.Jump\n')
    n0 = {'A': 94887301, 'E': 13988786}[X]
    print('%d pieces, %d passes, in %s' % (k, n0 + sum(a for a, _ in N), d), flush=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        fs = [ex.submit(lean, '%s_%d' % (P, i), HEAD % P + 'theorem %s_%d : runJ 100 %s%d 0 = (%s%d, %d, %d) := by decide +kernel\nend U89727.Jump\n' % (
            P, i, P, i, P, i + 1, a, r)) for i, (a, r) in enumerate(N)]
        for i, f in enumerate(fs):
            f.result()
            if i % 10 == 9:
                print('  %d pieces checked, %.0f s' % (i + 1, time.time() - t0), flush=True)
    T = ''.join('import %s_%d\n' % (P, i) for i in range(1, k)) + HEAD % (P + '_0')
    T += 'theorem start%s : Rch %d (blankCfg .%s) %s0.cfg := by\n  have h := go_nxt reach_%s2 (by decide +kernel)\n  rwa [show nxt %s2 = %s0 by decide +kernel] at h\n' % (X, n0, X, P, X, X, P)
    n = n0; prev = 'start' + X
    for i, (a, _) in enumerate(N):
        n += a; T += 'theorem at%s%d : Rch %d (blankCfg .%s) %s%d.cfg := go %s %s_%d\n' % (X, i + 1, n, X, P, i + 1, prev, P, i); prev = 'at%s%d' % (X, i + 1)
    m = {'A': ('H89727.trans', 'Link.H71717'), 'E': ('Link.H87823', 'Link.H149064')}[X]
    T += '/-- No halt in the first %d steps. -/\ntheorem lasts%s : Lasts %s .A %d ∧ Lasts %s .A %d := both_%s %s\n#print axioms lasts%s\nend U89727.Jump\n' % (n, X, m[0], n, m[1], n, X, prev, X)
    print(lean(P + '_end', T).strip())
    print('CHECKED: no halt in the first %d steps (more than 2^%d), %.0f s' % (n, n.bit_length() - 1, time.time() - t0))


if __name__ == '__main__':
    if len(sys.argv) < 2 or sys.argv[1] not in ('A', 'E'):
        sys.exit(__doc__)
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else os.cpu_count() or 1)
