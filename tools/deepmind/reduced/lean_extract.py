import re,sys,glob,os
SKIP=re.compile(r'ListBlank|Cfg|zB\b|applyView|evalSeg|target_tm|Prop\b|Turing|SegRegionKind|HalfTapeView|\+>|\{\{|Machine|ReachesPlus|Stmt')
def blocks(txt):
    txt=txt.split('-- END TRUSTED DEFINITIONS')[-1]
    txt=re.sub(r'/-.*?-/','',txt,flags=re.S)
    lines=txt.split('\n'); out=[]; cur=[]
    for ln in lines:
        if ln and not ln[0].isspace() and not ln.startswith('|') and not ln.startswith('deriving'):
            if cur: out.append('\n'.join(cur))
            cur=[]
        cur.append(ln)
    if cur: out.append('\n'.join(cur))
    return out
def extract(files):
    txt=''.join(open(f).read()+'\n' for f in files)
    keep=[]
    for b in blocks(txt):
        h=b.lstrip()
        h=re.sub(r'^@\[[^\]]*\]\s*','',h)
        h=re.sub(r'^(private|protected|noncomputable|public) ','',h)
        if not re.match(r'(def|abbrev|inductive|structure|instance)\b',h): continue
        if SKIP.search(b): continue
        b=re.sub(r'^@\[[^\]]*\]\s*','',b.lstrip())
        b=re.sub(r'^(private|noncomputable) ','',b)
        b=re.sub(r'deriving ([^\n]*)',lambda m:'deriving '+', '.join(x for x in m.group(1).split(',') if x.strip() in ('DecidableEq','Repr','BEq','Inhabited','Hashable')) if any(x.strip() in ('DecidableEq','Repr','BEq','Inhabited','Hashable') for x in m.group(1).split(',')) else '',b)
        keep.append(b)
    return keep
HDR='''notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
'''
if __name__=='__main__':
    d=sys.argv[1]
    files=sorted(glob.glob(d.rstrip('/')+'/*.lean'))
    print(HDR+'\n\n'.join(extract(files)))
