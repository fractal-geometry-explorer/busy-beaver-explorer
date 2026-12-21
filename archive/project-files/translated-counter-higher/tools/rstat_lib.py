def rstarts(ev):
    rs=[];prev=None
    for e in ev:
        if e[0]!='E': continue
        if prev is None or len(e[2])>prev: rs.append(e)
        prev=len(e[2])
    return rs
