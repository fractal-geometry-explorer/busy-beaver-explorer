import itertools,sys,re
def rows(m): return [m.split('_')[i] for i in range(6)]
def transform(m, perm, flip):
    # perm: list mapping old state index -> new state index
    R=rows(m); new=[None]*6
    for q in range(6):
        row=""
        for b in range(2):
            t=R[q][3*b:3*b+3]
            if t[0]=='-': row+="---"; continue
            d=t[1]
            if flip: d='L' if d=='R' else 'R'
            row+=t[0]+d+"ABCDEF"[perm[ord(t[2])-65]]
        new[perm[q]]=row
    return "_".join(new)
pat=re.compile(sys.argv[1])
H=[l.split()[-1] for l in open('/mnt/project-files/BB6_holdouts_608.txt') if l.strip()]
H=[h for h in H if re.match(r'^[01LR\-A-F_]{41}$',h)]
print(len(H))
for m in H:
    hits=set()
    for perm in itertools.permutations(range(6)):
        for flip in (0,1):
            s=transform(m,perm,flip)
            if pat.match(s): hits.add((s,"ABCDEF"[perm[0]]))
    for s,st in sorted(hits): print(m, '->', s, 'start', st)
