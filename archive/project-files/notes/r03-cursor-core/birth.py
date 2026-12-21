from rnd import one
for e0 in ('1RB','1LC','1RD'):
    print('=== E0',e0)
    for toks in [['|',8,'|',3],['|',7,'|',3],['|',3,'|',3],['|',2,'|',3],['|',1,'|',3],['|',1],['|',2],['|',5,'1',4,'|',3],['|',4,'0',3,'|',1],['|','|',3]]:
        r=one(e0,toks,1)
        print(' '.join(map(str,toks)),' -> ', r if r=='HALT' else r[0][1], '' if r=='HALT' else f'[{r[0][0]}]')
