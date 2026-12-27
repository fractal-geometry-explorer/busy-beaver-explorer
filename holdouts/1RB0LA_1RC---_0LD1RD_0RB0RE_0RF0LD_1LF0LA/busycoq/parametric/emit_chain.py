"""Write ChainCerts.v: the Run step certificates of the first ROUNDS rounds for Chain.v, from the round model of
py/round_check.py (its derive() with the steps recorded), numbers in hex, and the tail that proves the bound.
usage: python3 emit_chain.py ROUNDS > ChainCerts.v"""
import sys
import os
PY = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../py')
sys.path.insert(0, PY)
sys.set_int_max_str_digits(0)
sys.argv = [sys.argv[0], '0', '0'] + sys.argv[1:]
import importlib.util
src = open(os.path.join(PY, 'round_check.py')).read().split("real = int(")[0]
g = {'__name__': 'rc'}
exec(compile(src, 'round_check.py', 'exec'), g)
REC = []
# wrap the step recorders: re-define derive with recording by patching the closures' list
import re
dsrc = src[src.index('def derive(W):'):src.index('def predict(W):')]
dsrc = dsrc.replace("steps.append('inc')", "steps.append(('inc', k))")
dsrc = dsrc.replace("steps.append('overflow')", "steps.append(('over', c, I))")
dsrc = dsrc.replace("steps.append('odd')", "steps.append(('odd', K))")
dsrc = dsrc.replace("steps.append('even')", "steps.append(('even',))")
dsrc = dsrc.replace("steps.append('tail')", "steps.append(('tail',))")
dsrc = dsrc.replace("steps.append('overe')", "steps.append(('overe', c, J, K))")
exec(dsrc, g)
from psim import first_restart
S = first_restart()
W = g['norm']([list(t) for t in S.R[::-1]])[6:]
print('(* first packet:', W, '*)', file=sys.stderr)
rounds = int(sys.argv[3])
out = []
for k in range(rounds):
    st, steps, c, rest, gi = g['derive'](W)
    P, _ = g['predict'](W)
    def h(x): return hex(x)
    def f(s):
        t = s[0]
        if t == 'inc': return f'SInc {h(s[1])}'
        if t == 'over': return f'SOver {h(s[1])} {h(s[2])}'
        if t == 'odd': return f'SOdd {h(s[1])}'
        if t == 'even': return 'SEven'
        if t == 'tail': return 'STail'
        return f'SOvere {h(s[1])} {h(s[2])} {h(s[3])}'
    xs = []
    i = 0
    def lad(s):
        if s[0] != 'inc': return None
        x = s[1] + 1
        if x & (x - 1) or (x.bit_length() - 1) % 2: return None
        return (x.bit_length() - 1) // 2
    while i < len(steps):
        j = lad(steps[i])
        if j is not None and j >= 8 and i + 1 < len(steps) and steps[i + 1][0] == 'even':
            m = 0
            while i + 2 * m + 1 < len(steps) and lad(steps[i + 2 * m]) == j - m and steps[i + 2 * m + 1][0] == 'even':
                m += 1
            xs.append(f'L {h(j)} {h(m)}')
            i += 2 * m
        else:
            xs.append(f'C ({f(steps[i])})' if ' ' in f(steps[i]) else f'C {f(steps[i])}')
            i += 1
    out.append('([' + '; '.join(xs) + f'], {h(c)})')
    W = P
print('From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RoundEnd Chain.\nFrom Coq Require Import List NArith.\nImport ListNotations.\nOpen Scope N_scope.\nImport Chain.Chain.\nImport Ours RoundEnd.\nNotation "c -->* c\'" := (c -[tm]->* c\') (at level 40).')
cells = sum(b for a, b in W)
B = 10 ** (len(str(cells)) - 1)
print(f'(* cells of the final packet: {cells}; bound 10^{len(str(cells)) - 1} *)')
print(f'Definition B : N := {hex(B)}.')
print('Definition certs : list (list Cs * N) := [\n  ' + ';\n  '.join(out) + '].')

print(r'''
Lemma good_ok : good B certs = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(** The run from blank tape reaches, without halting, a restart whose packet holds at least B cells. *)
Theorem reaches : exists W, c0 -->* RS (tp W (const S0)) /\ (B <= cells W)%N.
Proof. exact (good_reach B certs good_ok). Qed.
Print Assumptions reaches.
''')
