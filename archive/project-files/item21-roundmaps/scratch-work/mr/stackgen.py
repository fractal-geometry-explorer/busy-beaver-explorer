"""Generate Lean files for the round families of the stack map: one symtm theorem per plain stretch of a macro run
(`macrorun.macro_run`), and per family one theorem that chains them with the loop lemmas of lean/Stack.lean."""
import sys
from macrorun import macro_run, Machine, symtm, Config, cfg_term

def family(M, name, start, doc, stop=None):
    kw = {} if stop is None else {'stop': stop}
    events, fin = macro_run(M, start, **kw)
    rules = []; lines = []
    st = Config.parse(start)
    vs = sorted(st.vars()); ctxs = st.contexts()
    binders = (f" ({' '.join(vs)} : Nat)" if vs else "") + (f" ({' '.join(ctxs)} : Tape)" if ctxs else "")
    lines.append(f"/-- {doc} -/")
    lines.append(f"theorem {name}{binders} :")
    lines.append(f"    Plus {cfg_term(st)} {cfg_term(fin)} := by")
    k = 0; have = None; first = True
    for ev in events:
        if ev[0] == 'seg':
            a, b = ev[1], ev[2]
            rn = f"{name}_s{k}"
            th, end = symtm.prove(M, rn, a, b, rotate=True, max_seg=20)
            rules.append(th)
            rvs = sorted(a.vars() | b.vars())
            rcs = []
            for x in a.contexts() + b.contexts():
                if x not in rcs: rcs.append(x)
            app = f"({rn} {' '.join('(' + v + ')' for v in rvs)} {' '.join(rcs)})"
            if have is None:
                if end.steps.surely_ge(1):
                    lines.append(f"  have h{k} := plus_of {app} rfl rfl")
                    have = 'plus'
                else:
                    lines.append(f"  have h{k} := star_of {app} rfl rfl")
                    have = 'star'
            else:
                piece = f"(star_of {app} rfl rfl)"
                lines.append(f"  have h{k} := {join(have, k)}{piece} (by tcfg) rfl)")
                have = 'plus' if have == 'plus' else 'star'
        else:
            mac = ev[1]
            lem = mac.lean
            plus = mac.name in ('dr', 'gdr', 'ex', 'exa', 'dra')
            if have is None:
                lines.append(f"  have h{k} := Plus.congr ({lem}) (by tcfg) rfl" if plus else f"  have h{k} := Star.congr ({lem}) (by tcfg) rfl")
                have = 'plus' if plus else 'star'
            else:
                piece = f"({lem})" if not plus else f"({lem}).star"
                if have == 'star' and plus:
                    lines.append(f"  have h{k} := h{k-1}.trans_plus (Plus.congr ({lem}) (by tcfg) rfl)")
                    have = 'plus'
                else:
                    lines.append(f"  have h{k} := {join(have, k)}{piece} (by tcfg) rfl)")
        k += 1
    assert have == 'plus', 'no step proved to be a step'
    lines.append(f"  exact Plus.congr h{k-1} rfl (by tcfg)")
    return rules, "\n".join(lines) + "\n", fin

def join(have, k):
    return f"h{k-1}.trans_star (Star.congr " if have == 'plus' else f"h{k-1}.trans (Star.congr "
