from forward import forward
def law(bl):
    """bl: blocks, the last one only as 'next'. returns list of new (k,b) for all but what the tail decides,
    or ('event',i,predicted list) or ('tie',i)"""
    c,g,ms,_=forward(bl);out=[]
    for i in range(len(bl)-1):
        v=g[i]-c[i+1]
        if v<0:
            if v>=-4 or i==0: return ('tie' if i else 'head',i,v,None)
            m,e=ms[i+1];p=g[i];b=bl[i][1];odd=b%2
            # leftover carry added to g by an H->D separator does not count
            if m=='D':
                lost=p+3; bn=4*(p+3)+6+(b-5 if odd else b-4)
            else:
                lost=2*(p+3)-e; bn=6*(p+3)+7+(b-5 if odd else b-6)
            res=out[:-1]+[(out[-1][0],bn),(bl[i+1][0]-lost,bl[i+1][1])]+list(bl[i+2:])
            return ('event',i,v,res,(m,e,p,b))
        out.append((v,5))
    return ('ok',None,None,out)
