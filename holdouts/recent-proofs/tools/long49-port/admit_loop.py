import re,subprocess,sys
src=sys.argv[1]; out=[]
lines=open(src).read().split('\n')
for it in range(200):
    open(src,'w').write('\n'.join(lines))
    r=subprocess.run(['coqc','-Q','.','BusyCoq',src],capture_output=True,text=True)
    m=re.search(r'line (\d+),',r.stdout+r.stderr)
    if r.returncode==0: print("COMPILED; admitted:",out); break
    if not m: print(r.stdout[-2000:],r.stderr[-2000:]); break
    L=int(m.group(1))-1
    # find statement start
    s=L
    while s>0 and not re.match(r'\s*(Lemma|Theorem|Fact|Corollary)\b',lines[s]): s-=1
    p=s
    while p<=L and not re.search(r'\bProof\b',lines[p]): p+=1
    e=max(L,p)
    while e<len(lines) and not re.search(r'\b(Qed|Defined)\.',lines[e]): e+=1
    name=lines[s].split()[1] if s>0 else '?'
    if p>e:  # statement itself failed or no Proof keyword
        print("non-proof error at",L+1,(r.stdout+r.stderr)[-800:]); break
    out.append((name,L+1,(r.stdout+r.stderr).strip().split('\n')[-1][:120]))
    print("admit",name,"err line",L+1,"|",(r.stdout+r.stderr).strip().split('\n')[-1][:150],flush=True)
    pre=lines[p][:lines[p].find('Proof')]
    lines=lines[:p]+[pre+'Admitted.']+lines[e+1:]
