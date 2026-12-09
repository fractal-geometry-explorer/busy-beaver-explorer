"""Rounds with a special right end and any list of active defects, as pieces (used by py/many.py for the births).

The tape left of the right end is `Y = Mid ws G` (lean/Many.lean): the wall side G and the active defects.  The
right end is run symbolically with Y an unknown context; each time the head enters Y (state D, carrying a 1, with
two images of t behind it) `mid_lift` with the gadget of G brings it back as `0 Y'` with Y' = Mid ws (G' t^2).
The run stops at the snapshot `E> 0^inf`."""
from bbtools.symtm import Config, Ctx, Rep, Blank, Lin, run, prove, left_term, right_term, tokens, STATES

DST, EST = STATES.index("D"), STATES.index("E")
TI = (0, 1, 0)


def split_two_ti(right):
    """right = [1, (010)^n ...] or literal cells: return the tokens after `1 tI tI`."""
    assert right[0] == 1, right
    r = list(right[1:])
    need = 2
    out = []
    while need:
        t = r.pop(0)
        if isinstance(t, Rep) and t.word == TI:
            if t.n.surely_ge(need):
                rest = t.n - need
                if not rest.is_zero():
                    r.insert(0, Rep(TI, rest))
                need = 0
            else:
                raise RuntimeError(f"cannot take two tI from {t}")
        elif isinstance(t, int):
            r.insert(0, t)
            cells = [r.pop(0) for _ in range(3)]
            if tuple(cells) != TI:
                raise RuntimeError(f"not tI: {cells}")
            need -= 1
        else:
            raise RuntimeError(f"not tI: {t}")
    return r


def pieces(m, name, endstart, G0, gadget, ctxs="YZWVU"):
    """Returns (lean texts, steps expression pieces, Lean chain body lines, final left tokens with the last context,
    last G).  endstart: right-end tokens after the context, e.g. '(110)^z+4 0 110 110 1 0 1 0'."""
    texts, body, costs = [], [], []
    G = G0
    k = 0
    cfg = Config([Ctx(ctxs[0])] + (tokens(endstart) if isinstance(endstart, str) else list(endstart)), EST, [Blank()])
    hs = []
    while True:
        cur = ctxs[k]
        stop = lambda c: (not c.steps.is_zero()) and (c.left == [Ctx(cur)] or (c.state == EST and c.right == [Blank()]))
        fin = run(m, cfg.copy(), stop, max_moves=200000)
        pname = f"p_{name}_{k}"
        txt, fin2 = prove(m, pname, cfg, fin, count_first=True, max_seg=400, doc=f"{name}: right-end piece {k + 1}.")
        texts.append(txt)
        costs.append(f"({fin.steps.lean()})")
        Gt = f"Mid ws ({left_term(G)})"
        hs.append(f"q{k}")
        body.append(f"  have q{k} := {pname} {' '.join(sorted(cfg.vars() | fin.vars()))} ({cur} := {Gt})")
        if fin.left != [Ctx(cur)]:
            return texts, costs, body, hs, fin, G, cur
        if fin.state != DST:
            raise RuntimeError(f"enters {cur} in {fin}")
        R1 = split_two_ti(fin.right)
        start, endc, G2 = gadget(m, G)
        gname = f"g_{name}_{k}"
        gt, gfin = prove(m, gname, start, endc, count_first=True, max_seg=400, doc=f"{name}: gadget {k + 1}.")
        texts.append(gt)
        costs.append(f"(costL ws + ({gfin.steps.lean()}) + costR ws)")
        gv = " ".join(sorted(start.vars()))
        gc = " ".join(x for x in start.contexts() if x != "R")
        body.append(f"  have m{k} := mid_lift (G' := {left_term(G2)}) ({gname} {gv} {gc}) ws ({right_term(R1)})")
        hs.append(f"m{k}")
        G = G2 + [Rep((1, 1, 0), Lin(2))]
        k += 1
        cfg = Config([Ctx(ctxs[k]), 0], DST, R1)
