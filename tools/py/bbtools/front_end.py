"""The two-word sweepers: how close does the front of a round come to the end of the word?

tools/lean/TM/FrontEnd.lean proves for the eleven machines of bbtools.tokens: a halt needs a round r in which the front comes
to a place with g tokens left, 3^g < 250 (r + 1)^2.  This program writes the Lean file that ties the theorem to each machine,
and measures how far the runs stay away from the condition.

usage: python3 -m bbtools.front_end write              holdouts/*/lean/End.lean for all eleven
       python3 -m bbtools.front_end far                holdouts/*/lean/Far.lean and check_big.sh for all eleven (8,000 rounds)
       python3 -m bbtools.front_end near MACHINE K     fewest tokens left in rounds 200 to K, against what a halt needs (1000: 5 s)
       python3 -m bbtools.front_end weight MACHINE K   3^d / (visits expected at the last block of d digits), its largest value
"""
import math
import os
import re
import sys

from bbtools import push
from bbtools.tokens import ONE, S, read, visits

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..')
R = 200
RULE = {'rule_a': ('oneA_fits', 'oneA_any'), 'rule_b': ('oneB_fits', 'oneB_any'), 'rule_e': ('oneE_fits', 'oneE_any'),
        'rule_f': ('oneF_fits', 'oneF_any'), 'rule_g': ('oneG_fits', 'oneG_any'),
        'rule_c': ('(oneC_fits (by decide) (by decide))', '(oneC_any _ _)'),
        'rule_d': ('(oneD_fits (by decide) (by decide))', '(oneD_any _ _)')}


def rule(name):
    return ONE[name].__qualname__.split('.')[0]


def still(name, word):
    """The part of the word that a round does not change: its length, the visits behind it, the visits promised to the rest."""
    n, a, k = 1, 0, 0
    for t in word:
        if t == S:
            n, a = 2 * n, 2 * a
        else:
            r, b = (a + t) % 3, (a + t) // 3
            if r == 0 and (n + 2) % 3 == t:
                n, a = (n + 2) // 3, b
            elif r == 1 and rule(name) == 'rule_a' and n and (n - 1) % 3 == t:
                n, a = 1 + (n - 1) // 3, b + 1
            else:
                break
        k += 1
    return k, n, a


def number(digits):
    """The visits made to a block of digits: digits = num(A)."""
    a = 0
    for d in reversed(digits):
        a = 3 * a + d - 1
    return a


def toks(word):
    """A list of tokens in Lean, runs written short."""
    out, i = [], 0
    while i < len(word):
        j = i
        while j < len(word) and word[j] == word[i]:
            j += 1
        t = '.sep' if word[i] == S else '.d%d' % word[i]
        if j - i > 5:
            out.append('List.replicate %d %s' % (j - i, t))
        elif out and out[-1].startswith('['):
            out[-1] = out[-1][:-1] + ''.join(', ' + t for _ in range(j - i)) + ']'
        else:
            out.append('[' + ', '.join([t] * (j - i)) + ']')
        i = j
    return ' ++ '.join(out) or '[]'


def write(name):
    word = read(push.TABLES[name][3])
    for _ in range(R):
        word = visits(name, word, 1)[0]
    k, n, b = still(name, word)
    cut = len(word) - word[::-1].index(S)
    k = min(k, cut)
    k, n, b = still(name, word[:k])
    front = open(os.path.join(ROOT, 'holdouts', name, 'lean', 'Front.lean')).read()
    ns = re.search(r'^namespace (\S+)\.Front', front, re.M).group(1)
    l0 = re.search(r'theorem stop_of_halts .*Reach one (\[.*?\]) k l', front).group(1)
    fits, any_ = RULE[rule(name)]
    stay = 'stillA_ok (by decide) (by decide +kernel)' if rule(name) == 'rule_a' else 'still_ok (by decide +kernel)'
    text = f'''import Front
import TM.FrontEnd

/-!
# {name}: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace {ns}.End

open TM TM.Push TM.Front {ns}.Push {ns}.Front

/-- The beginning of the word after {R} rounds; no later round of a run without a halt changes it. -/
def P : List Tok := {toks(word[:k])}

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := {toks(word[k:cut])}

theorem still_P : Still one P {n} {b} := {stay}

theorem word_{R} : Start one {l0} 10000 {R} P Q ({n} + {b})
    {number(word[cut:])} := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ {R}` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, {R} ≤ r ∧ Reach one {l0} r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end {fits} {any_} still_P word_{R} a b

end {ns}.End
'''
    path = os.path.join(ROOT, 'holdouts', name, 'lean', 'End.lean')
    open(path, 'w').write(text)
    print('wrote', name, 'P', k, 'Q', cut - k)


# Far.lean: after FAR rounds more than 10^STEPS visits have been counted, for each of the eleven
FAR, STEPS = 8000, 4700


def far(name):
    d = os.path.join(ROOT, 'holdouts', name, 'lean')
    front = open(os.path.join(d, 'Front.lean')).read()
    ns = re.search(r'namespace (H\d+)\.Front', front).group(1)
    bound = re.search(r'(steps_of_mir <\| )?runs_bound (rows \(\.in[lr] rfl\) cbase one_ok start)', front)
    minutes = 'about eight minutes' if rule(name) == 'rule_a' else 'about two minutes'
    with open(os.path.join(d, 'Far.lean'), 'w') as f:
        f.write(f"""import Front
import TM.FrontFar

/-!
# {name}: {FAR:,} rounds in compiled code

An instance of `tools/lean/TM/FrontFar.lean`, written by `tools/py/bbtools/front_end.py`.  Check it with `check_big.sh`
({minutes}).
-/

namespace {ns}.Far

open TM TM.Push TM.Front {ns}.Push {ns}.Front

/-- **The machine is still running after `10 ^ {STEPS}` steps** (`native_decide`). -/
theorem runs_far : ∃ c, TM.steps trans (10 ^ {STEPS}) (blankCfg .A) = some c :=
  {bound.group(1) or ''}far_bound {bound.group(2)} (k := {FAR}) (f := 1000000) (by native_decide)

end {ns}.Far
""")
    p = os.path.join(d, 'check_big.sh')
    with open(p, 'w') as f:
        f.write(f"""#!/bin/bash
# {FAR:,} rounds, more than 10^{STEPS} steps (Far.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh): {minutes}.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Push.lean Front.lean" Far.lean
""")
    os.chmod(p, 0o755)


def near(name, k):
    word, best = read(push.TABLES[name][3]), None
    for r in range(k + 1):
        old = word
        word, path = visits(name, old, 1)
        if r < R:
            continue
        # tokens left where the front is back in step (or where it still was, if it is never back)
        last = [i for i, (_, mode, _, _) in enumerate(path) if mode == 'W'][:1] or [len(path) - 1]
        left = len(old) - path[last[0]][0]          # the front writes as many tokens as it reads
        block = len(old) - (len(old) - old[::-1].index(S))
        need = math.log(250 * (r + 1) ** 2, 3)
        item = (left - need, r, left, block)
        best = min(best or item, item)
    print('%s, rounds %d to %d: closest in round %d, %d tokens left (last block %d digits), a halt needs %d; last block now %d digits'
          % (name, R, k, best[1], best[2], best[3], math.ceil(math.log(250 * (best[1] + 1) ** 2, 3)) - 1, block))


def weight(name, k):
    word, top = read(push.TABLES[name][3]), 0
    for r in range(1, k + 1):
        word = visits(name, word, 1)[0]
        if r <= 80:
            continue
        j, n, b = still(name, word)
        cut = len(word) - word[::-1].index(S)
        if j > cut:
            continue
        log = math.log(n + b, 3) + sum(math.log(2, 3) if t == S else -1 for t in word[j:cut])
        top = max(top, 3 ** (len(word) - cut - log))
    print('%s, rounds 81 to %d: 3^d is at most %.4f times the visits expected at the last block; a stop needs 9' % (name, k, top))


if __name__ == '__main__':
    if sys.argv[1:] == ['far']:
        for name in ONE:
            far(name)
    elif sys.argv[1:] == ['write']:
        for m in ONE:
            write(m)
    elif len(sys.argv) == 4 and sys.argv[1] in ('near', 'weight'):
        {'near': near, 'weight': weight}[sys.argv[1]](sys.argv[2], int(sys.argv[3]))
    else:
        sys.exit(__doc__)
