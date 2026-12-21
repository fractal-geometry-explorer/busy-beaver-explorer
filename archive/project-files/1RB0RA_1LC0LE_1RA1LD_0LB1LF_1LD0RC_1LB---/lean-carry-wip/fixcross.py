"""Post-process symtm proofs: state each repeat crossing for a variable count first (gI), then instantiate.
Avoids Lean unifying `app [] (rep (c+9) ..)` with `rep (c+9) ..`, which takes time exponential in the offset."""
import re
def word(s): return [x.strip()=='true' for x in s.strip('[]').split(',') if x.strip()]
def chain(bs, inner):
    out=inner
    for b in reversed(bs): out=f"cons {'true' if b else 'false'} ({out})"
    return out
def lw(bs): return '['+', '.join('true' if b else 'false' for b in bs)+']'
CR=re.compile(r'^  have (c\d+) : ∀ L R : Tape, steps (\d+) ⟨app (\[[^\]]*\]) L, app (\[[^\]]*\]) R, \.(\w)⟩ = some ⟨app (\[[^\]]*\]) \(app (\[[^\]]*\]) L\), R, \.(\w)⟩ := fun _ _ => rfl$')
CL=re.compile(r'^  have (c\d+) : ∀ L R : Tape, steps (\d+) ⟨app (\[[^\]]*\]) L, app (\[[^\]]*\]) R, \.(\w)⟩ = some ⟨L, app (\[[^\]]*\]) \(app (\[[^\]]*\]) R\), \.(\w)⟩ := fun _ _ => rfl$')
def fix(txt):
    L=txt.split('\n'); out=[]; info={}
    i=0
    while i<len(L):
        l=L[i]
        m=CR.match(l)
        if m:
            c,s,u,w,q,u2,v,q2=m.groups(); info[c]=('r',s,word(u),w,v,q)
        m=CL.match(l)
        if m:
            c,s,w,u,q,u2,v,q2=m.groups(); info[c]=('l',s,word(u),w,v,q)
        m2=re.match(r'^    (cross_[rl]) trans (c\d+) (.*)$', L[i+1]) if i+1<len(L) else None
        if m2 and l.endswith(':='):
            c=m2.group(2); d,s,u,w,v,q=info[c]
            g='g'+c[1:]
            if d=='r':
                ty=f"∀ (k : Nat) (L R : Tape), steps (k * {s}) ⟨{chain(u,'L')}, rep k {w} R, .{q}⟩ = some ⟨{chain(u,f'rep k {v} L')}, R, .{q}⟩"
            else:
                ty=f"∀ (k : Nat) (L R : Tape), steps (k * {s}) ⟨rep k {w} L, {chain(u,'R')}, .{q}⟩ = some ⟨L, {chain(u,f'rep k {v} R')}, .{q}⟩"
            out.append(f"  have {g} : {ty} :=")
            out.append(f"    {m2.group(1)} trans {c}")
            out.append(l)
            out.append(f"    {g} {m2.group(3)}")
            i+=2; continue
        out.append(l); i+=1
    return '\n'.join(out)
if __name__=='__main__':
    import sys
    s=open(sys.argv[1]).read(); open(sys.argv[2],'w').write(fix(s))
