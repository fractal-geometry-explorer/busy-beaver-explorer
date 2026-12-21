def dv(z,phi):
    # z cells, followed by bulk of P pairs with P%3==phi; right-index of pair at cell st: idx = P + (len(z)-st)//2 -1 ... compute from right
    N=len(z); off=N%2; npz=(N-off)//2
    out=[]
    if off: out.append('<%s>'%z[0])
    for j in range(npz):
        st=off+2*j; pr=z[st:st+2]
        idx=phi+(npz-1-j)
        if pr=='10': out.append('.')
        elif pr=='00': out.append('Dab'[(idx-2)%3])   # D = on bulk lattice
        elif pr=='11': out.append('J')
        else: out.append('o')
    return ''.join(out)
