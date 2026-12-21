import acc2,sys
TM=sys.argv[1]; r=[int(c) for c in sys.argv[2]]; R=int(sys.argv[3])
calls=acc2.mk(TM)
for k in range(R): r=calls([1,0]+r,1)
for u,c in sorted(acc2.LOG.items(),key=lambda x:-x[1]):
    print(c,''.join(map(str,u)))
