import sys
sys.path.insert(0,'.')
from sweeps import bounce_depth
x=int(sys.argv[1]); Y=int(sys.argv[2]); Z=int(sys.argv[3]); step=int(sys.argv[4]) if len(sys.argv)>4 else 1
print('x=%d rows y, cols z=1..%d step %d'%(x,Z,step))
for y in range(1,Y+1):
    print('%3d '%y+''.join(bounce_depth(f"1^{x} 2^{y} 3 1^{z} 2 1 2",nev=1) for z in range(1,Z+1,step)),flush=True)
