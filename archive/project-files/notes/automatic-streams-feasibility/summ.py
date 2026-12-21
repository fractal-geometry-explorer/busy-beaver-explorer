import sys,glob,os
for fn in sorted(glob.glob(sys.argv[1]+'/*.txt')):
    m=os.path.basename(fn)[:-4]; L=open(fn).read().split('\n')
    hdr=L[0] if L[0].startswith('#') else L[0]+' '+L[1]
    best={}
    for l in L:
        if '|' not in l or l.startswith('#'): continue
        c,r,lf=[x.split() for x in l.split('|')]
        for side,d in(('R',r),('L',lf)):
            e=int(d[0]); n=int(d[1].rstrip('+')); capped=d[1].endswith('+')
            if e<5000: continue
            ratio=n/e if not capped else max(n/e, 0)  # capped => lower bound
            key=(capped, ratio)
            if side not in best or key<best[side][0]: best[side]=(key,c[0],e,d[1],d[2],d[3],d[4])
    print(m, hdr.replace('# steps','').strip())
    for s in best: print('   ',s,'cut',best[s][1],'entries',best[s][2],'distinct',best[s][3],'lastnew',best[s][4],'in',best[s][5],'out',best[s][6])
