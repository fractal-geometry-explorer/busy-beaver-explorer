"""Left rows of the stage law in normalized form (LInc): an increment entering a left unit in state D at the unit's
first cell (a 0), with a 0 on its right, comes back on that right cell in state A.  Works for both bounce kinds
(E1 = 0RE: the exit in E is followed by E0 -> C0 -> A; E1 = 0RA: a carry exits straight in A).
usage: lrows.py MACHINE  > rows.lean"""
import sys
def ptab(m):
    T={}
    for i,blk in enumerate(m.split('_')):
        for b in (0,1):
            t=blk[3*b:3*b+3]
            T[('ABCDEF'[i],b)]=None if '-' in t else (int(t[0]), 1 if t[1]=='R' else -1, t[2])
    return T
M=sys.argv[1]; T=ptab(M); S='ABCDEF'
assert T[('C',0)]==(0,1,'A')
def Bv(b): return 'true' if b else 'false'
def tape(cells, tail):
    s=tail
    for c in reversed(cells): s='cons %s (%s)'%(Bv(c), s)
    return s
def row(name, doc, tcells, top=False):
    m=len(tcells)
    cells={0:False,1:False}
    for i,c in enumerate(tcells): cells[-(i+1)]=bool(c)
    nz=-(m+1)              # nested stream's first cell
    if not top: cells[nz]=False
    lo=nz if not top else -m
    zi=0
    zn=lambda i:'z' if i==0 else 'z%d'%i
    p=0; st='D'
    def cfg():
        if top:
            left=[cells.get(j,False) for j in range(p-1, lo-1, -1)]; lt='blank'
        else:
            assert p>=nz
            left=[cells[j] for j in range(p-1, nz-1, -1)] if p>nz else []
            lt=zn(zi)
        right=[cells.get(j,False) for j in range(p,2)]
        return '⟨%s, %s, .%s⟩'%(tape(left,lt), tape(right,'R'), st)
    y0=(tape([cells[j] for j in range(-1, lo-1, -1)],'blank') if top else tape([cells[j] for j in range(-1, nz-1, -1)], 'z'))
    out=[]; hyps=[]; k=0; start=cfg()
    for _ in range(100000):
        if p==1 and st=='A':
            assert cells[0] is False and cells[1] is False
            out.append(('seg',k,start,cfg())); break
        assert p<=1, 'reads R'
        if not top and p==nz and st=='D':
            out.append(('seg',k,start,cfg()))
            assert cells[nz+1] is False, 'nested right cell not 0'
            hyps.append((zn(zi),zn(zi+1))); zi+=1
            rest=tape([cells.get(j,False) for j in range(nz+2,2)],'R')
            out.append(('nest',len(hyps),rest))
            cells[nz]=False; st='A'; p=nz+1; k=0; start=cfg(); continue
        if not top: assert p>=nz, 'went left of nested cell'
        b=cells.get(p,False)
        a=T[(st,int(b))]
        assert a is not None, 'halt'
        cells[p]=bool(a[0]); p+=a[1]; st=a[2]; k+=1
        if top and p<lo: lo=p
    else: raise Exception('loop')
    if k==0 and out[-1][0]=='seg' and out[-1][1]==0: out.pop()
    y1=tape([cells.get(j,False) for j in range(-1, lo-1, -1)],'blank') if top else tape([cells[j] for j in range(-1, nz-1, -1)], zn(zi))
    # y' is the tape strictly left of cell 0
    zs=' '.join(zn(i) for i in range(zi+1)) if not top else ''
    hs=' '.join('(h%d : LInc %s %s)'%(i+1,a,b) for i,(a,b) in enumerate(hyps))
    L=['/-- %s -/'%doc, ('theorem %s%s %s :'%(name, (' {%s : Tape}'%zs) if zs else '', hs)).replace('  :',' :'),
       '    LInc (%s) (%s) := by'%(y0,y1), '  intro R']
    names=[]; si=0
    for o in out:
        if o[0]=='seg':
            if o[1]==0: continue
            L.append('  have s%d : steps %d %s = some %s := rfl'%(si,o[1],o[2],o[3])); names.append('s%d'%si); si+=1
        else:
            L.append('  obtain ⟨t%d, c%d⟩ := h%d (%s)'%(o[1],o[1],o[1],o[2])); names.append('c%d'%o[1])
    ch=names[-1]
    for n in reversed(names[:-1]): ch='steps_seq trans %s (%s)'%(n,ch)
    L.append('  exact ⟨_, %s⟩'%ch)
    return '\n'.join(L), len(hyps)
rows=[('lv_d0','A digit 0 (`100`): becomes 1.',[0,1]),('lv_d1','A digit 1 (`110`): becomes 2.',[1,1]),
      ('lv_d2','A digit 2 (`010`): becomes 0 and passes one increment on.',[1,0]),
      ('lv_sep','A separator `1010`: passes two increments on.',[1,0,1])]
for r in rows:
    s,n=row(*r); print(s); print()
    sys.stderr.write('%s nested %d\n'%(r[0],n))
s,n=row('lv_top','The top `1 0` and blank tape: a new digit 0 below it.',[1],top=True); print(s)
