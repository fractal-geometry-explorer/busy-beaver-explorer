import sys
def xform(M,mir,qi,qo):
    st="ABCDEF"; perm={}
    # build permutation sending qi->B, qo->C, others fill remaining in order
    perm[qi]='B'; perm[qo]='C'
    rest=[s for s in st if s not in perm]; free=[s for s in st if s not in perm.values()]
    for a,b in zip(rest,free): perm[a]=b
    groups=M.split('_'); new=[None]*6
    for i,g in enumerate(groups):
        out=''
        for b in (0,1):
            t=g[3*b:3*b+3]
            if t[2]=='-': out+='---'; continue
            d=t[1]
            if mir: d={'L':'R','R':'L'}[d]
            out+=t[0]+d+perm[t[2]]
        new[st.index(perm[st[i]])]=out
    return '_'.join(new)
if __name__=='__main__': print(xform(sys.argv[1],sys.argv[2]=='1',sys.argv[3],sys.argv[4]))
