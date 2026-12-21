import sys, pickle
res=pickle.load(open('pref.pkl','rb'))
S,T=pickle.load(open('/root/w/tailtable8.pkl','rb'))
def lb(s): return '[' + ', '.join('true' if ch=='1' else 'false' for ch in s) + ']'
def nat(e):  # 'c+8' -> '(c + 8)', '6' -> '6'
    e=str(e)
    if e.startswith('c+'): return f"(c + {e[2:]})"
    return e
L=["import TailRules","import Carry","","/-! tail-end restatements (generated) -/","","namespace H112769","set_option linter.unusedSimpArgs false","open TM",""]
for i,t in enumerate(S): L.append(f"def t{i} : Tape := app {lb(t)} blank")
L.append("def tl : Nat → Tape"); L += [f"  | {i} => t{i}" for i in range(len(S))]; L.append("  | _ => blank"); L.append("")
for (nm,i,name,cspec,sig,n,Fs,j,(k,_)) in res:
    t=S[i]; suf=t[k:]
    b = 0 if name=='Z0' else 1
    a = f"(c + {cspec[1]+6})" if cspec[0]=='sym' else str(cspec[1]+6)
    sg = '.C' if sig=='C' else f".{sig} {nat(n)}"
    fs = '[' + ', '.join(f"({nat(x)}, {nat(y)})" if x!='Q' else f"(0, 0), (0, 0), (0, 0), (0, {nat(y)})" for x,y in Fs) + ']'
    cb = "(c : Nat) " if cspec[0]=='sym' else ""
    cargs = "c " if cspec[0]=='sym' else ""
    L.append(f"theorem e_{nm} {cb}(X : Tape) :")
    L.append(f"    ∃ k, steps k ⟨X, enc {a} {b} (tl {i}), .A⟩ = some ⟨X, Sig.tape ({sg}) (encs {fs} (tl {j})), Sig.st ({sg})⟩ := by")
    L.append(f"  have h := {nm} {cargs}X" + (f" (app {lb(suf)} blank)" if suf else ""))
    L.append(f"  simp only [tl, t{i}, t{j}, enc, encs, Sig.tape, Sig.st, W, V, app_cons, app_nil, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢")
    L.append(f"  exact ⟨_, h⟩")
    L.append("")
L.append("end H112769")
open('TailEnd.lean','w').write('\n'.join(L)+'\n')
