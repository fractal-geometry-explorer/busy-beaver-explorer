def rle(x):
    out=[]
    for r in x:
        if out and out[-1][0]==r: out[-1][1]+=1
        else: out.append([r,1])
    return ' '.join(f'{r}' if c==1 else f'{r}^{c}' for r,c in out)
