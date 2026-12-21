import subprocess,re,sys
sys.path.insert(0,'/tmp/g140')
def tape(ds):
    assert ds[0]==1
    return '11'+'011'+''.join('0011'+'011'*(d-1) for d in ds[1:])
def untape(t):
    t=t[5:]; return [1]+[1+len(g)//3 for g in re.findall(r'0011((?:011)*)',t)]
def run(ds,maxs=10**10):
    o=subprocess.run(['/tmp/g140/d/dsim',str(maxs)],input=tape(ds),capture_output=True,text=True).stdout.split()
    if o[0] in('HALT','LIMIT','OOB'): return o
    return int(o[0]),untape(o[1])
if __name__=='__main__':
    print(run([1,2,1])); print(run([1,4,3])); print(run([1,2,4,2]))
