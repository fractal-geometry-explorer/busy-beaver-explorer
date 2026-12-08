import re, sys
# Like gen_rows.py, but each proved arm is its own theorem (caps Lean's memory).
# Usage: gen_rows2.py FAMILY NARGS NAME STMT_FILE NEXTRA [NIMPL]
sys.path.insert(0, 'py')
from gen_rows import lines_of, SIMP
KW = {'two', 'five', 'big', 'm0', 'm1'}
def idents(p):
    out = []
    for m in re.finditer(r'(?<![.\w])([A-Za-z_][A-Za-z0-9_]*)', p):
        w = m.group(1)
        if w in KW or w == '_': continue
        if w not in out: out.append(w)
    return out
def split_stmt(stmt):
    # "∀ {binders}, BODY" -> (binder string, body)
    m = re.match(r'∀\s*(.*?),\s*\n?(.*)', stmt, re.S)
    binders, body = m.group(1), m.group(2)
    return binders, body
def gen(fam, nargs, name, stmt, nextra, nimpl):
    binders, body = split_stmt(stmt)
    argnames = re.findall(r'\{([^}:]*):', binders)[0].split()  # first binder group: the family's args
    # result binders: all binder groups except the first and the S one
    groups = re.findall(r'\{([^}]*)\}', binders)
    rest = [g for g in groups[1:] if not g.strip().startswith('S ')]
    aux = []
    main = ['theorem %s : %s' % (name, stmt)]
    k = 0
    for arm in lines_of(fam):
        head, rhs = arm[0].split(' => ', 1)
        parts = [p.strip() for p in head[4:].split(', ')]
        pats = parts[:nargs]
        nh = len(parts) - nargs
        hyp = ['h'] + ['h%d' % (i + 1) for i in range(nh)] + ['hx%d' % i for i in range(nextra)]
        if rhs.strip() == 'rfl':
            pats = [('n%d' % i if p == '_' else p) for i, p in enumerate(pats)]
            vs = idents(' '.join(pats))
            # substitute the family's args (and S) in the body
            sub = dict(zip(argnames + ['S'], pats[:len(argnames)] + [pats[-1]]))
            b = body
            for a, p in sub.items():
                b = re.sub(r'(?<![\w.])%s(?![\w])' % re.escape(a), '(%s)' % p, b)
            nat = [v for v in vs if v != 'S']
            bnd = ('(%s : Nat) ' % ' '.join(nat) if nat else '') + ('(S : List Sg) ' if 'S' in vs else '')
            an = '%s_%d' % (name, k); k += 1
            mf = 'have mf := mfacts (flat S)\n  ' if re.search(r':: S$', pats[-1]) else ''
            tac = ("by\n  intro %s\n  cases h\n  %srevert h2 %s%s\n  %s\n  repeat' split\n  all_goals (intros; pow_facts; omega)"
                   % (' '.join(hyp), mf, ' '.join('hx%d' % i for i in range(nextra)), ' mf' if mf else '',
                      SIMP.replace('\n      ', '\n    ')))
            aux.append('theorem %s %s%s :\n    %s := %s\n' % (an, bnd, ' '.join('{%s}' % g for g in rest), b, tac))
            main.append('  | %s => %s %s %s' % (', '.join(pats) + ', _' * nimpl + ', ' + ', '.join(hyp), an,
                                               ' '.join(vs), ' '.join(hyp)))
        else:
            main.append('  | %s => %s' % (', '.join(pats) + ', _' * nimpl + ', ' + ', '.join(hyp), '\n'.join([rhs] + arm[1:])))
    return '\n'.join(aux) + '\n' + '\n'.join(main)
if __name__ == '__main__':
    fam, nargs, name, stmtf, nextra = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], int(sys.argv[5])
    nimpl = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    print(gen(fam, nargs, name, open(stmtf).read().strip(), nextra, nimpl))
