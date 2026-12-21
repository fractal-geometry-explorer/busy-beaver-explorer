import pickle,sys
exec(open('wstruct.py').read().split("for k in range(1,int")[0])
for k in range(1,int(sys.argv[1])+1):
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    if k%2==1 and k>=int(sys.argv[2]):
        g=[x[1] for x in W if x[0]==0]
        i=g.index(6)  # first tail
        print(k,[x for x in g[:i] if geo(x) is None][:14])
