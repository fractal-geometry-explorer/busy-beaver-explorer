RULES=[('000','stop'),('1100','stop'),('11001','stop'),('11','halt'),
       ('10','cont',''),('0001','cont','10'),('101','cont',''),('0100','cont',''),('01001','cont','')]
def step(w):
    for r in RULES:
        if w.endswith(r[0]):
            if r[1]!='cont': return r[1]
            return ('cont', w[:-len(r[0])]+r[2])
    return None
def run(word):  # word left-to-right; carry starts at its right end; cells beyond left are 0
    w=''; i=len(word)
    while True:
        r=step(w)
        while r is not None and r not in ('stop','halt'):
            w=r[1]; r=step(w) if w else None
        if r in ('stop','halt'): return r
        i-=1; w=(word[i] if i>=0 else '0')+w
