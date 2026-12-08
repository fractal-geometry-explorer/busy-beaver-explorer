import re, sys
# Usage: gen_rows.py FAMILY NARGS OUTNAME STATEMENT_FILE HYPS
# Reads XRace.lean pattern lines of FAMILY_total and emits a rows lemma.
src = open('XRace.lean').read()
SIMP = """simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
      List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
      nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
      r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
      r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
      Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]"""
def lines_of(fam):
    i = src.index('theorem %s_total' % fam)
    j = src.index('\ntheorem', i + 10)
    body = src[i:j].split('\n')[1:]
    arms = []
    cur = None
    for l in body:
        if l.startswith('  | '):
            if cur: arms.append(cur)
            cur = [l]
        elif cur is not None and l.strip():
            cur.append(l)
    if cur: arms.append(cur)
    return arms
def gen(fam, nargs, name, stmt, nextra, revs, nimpl=4):
    out = ['theorem %s : %s' % (name, stmt)]
    for arm in lines_of(fam):
        head, rest = arm[0].split(' => ', 1)
        parts = [p.strip() for p in head[4:].split(', ')]
        pats = parts[:nargs]
        nh = len(parts) - nargs
        pat = ', '.join(pats) + ', _' * nimpl + ', h' + ''.join(', h%d' % (k + 1) for k in range(nh)) + ''.join(', hx%d' % k for k in range(nextra))
        if rest.strip() == 'rfl':
            last = pats[-1]
            mf = 'have mf := mfacts (flat S)\n    ' if re.search(r':: S$', last) else ''
            tac = ("by\n    cases h\n    %srevert h2 %s%s\n    %s\n    repeat' split\n    all_goals (intros; pow_facts; omega)"
                   % (mf, ' '.join('hx%d' % k for k in range(nextra)), ' mf' if mf else '', SIMP))
            out.append('  | %s => %s' % (pat, tac))
        else:
            out.append('  | %s => %s' % (pat, '\n'.join([rest] + arm[1:])))
    return '\n'.join(out)
if __name__ == '__main__':
    fam, nargs, name, stmtf, nextra = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], int(sys.argv[5])
    nimpl = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    stmt = open(stmtf).read().strip()
    print(gen(fam, nargs, name, stmt, nextra, None, nimpl))
