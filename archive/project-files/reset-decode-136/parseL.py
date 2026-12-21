def parseL(t,lo,hub):
    # t: tape string with absolute start lo; returns digits list low->high
    i=hub-2-lo; d=[1 if t[i]=='1' else 0]; j=1
    while True:
        a=hub-2-5*j-lo
        if a<0: break
        w=t[a:a+5]
        if w=='11011': d.append(1)
        elif w=='01011': d.append(0)
        else: break
        j+=1
    return d
def val(d): return sum(b<<i for i,b in enumerate(d))
