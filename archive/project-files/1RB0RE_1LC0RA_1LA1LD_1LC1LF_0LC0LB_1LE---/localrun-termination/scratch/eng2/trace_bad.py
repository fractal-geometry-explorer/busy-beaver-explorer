import sr,pickle,os,sys,subprocess
summ,ex=pickle.load(open('solve%s.pkl'%(os.environ.get('TRUNC','')+os.environ.get('TRUNCB','')),'rb'))
pickle.dump(ex['ROOT'],open('rootgraph.pkl','wb'))
print(subprocess.run(['python3','path.py','rootgraph.pkl','exitA'],capture_output=True,text=True).stdout)
# follow: for each child key with an A or B exit used in path, show its path
def show(k,want):
    pickle.dump(ex[k],open('gx.pkl','wb'))
    print('==',k,want); print(subprocess.run(['python3','path.py','gx.pkl',want],capture_output=True,text=True).stdout)
for k in sys.argv[1:]:
    kk,w=k.split('|'); show(kk,w)
