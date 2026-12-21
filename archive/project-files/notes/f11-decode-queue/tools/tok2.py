import sys,re
w=sys.argv[1]
pat=re.compile('(?:%s){3,}'%w)
def comp(t):
    s=pat.sub(lambda mm:' %s^%d '%(w,len(mm.group())//len(w)),t)
    s=re.sub('1{5,}',lambda mm:' 1^%d '%len(mm.group()),s)
    return re.sub(' +',' ',s)
if __name__=='__main__':
  for line in sys.stdin:
    p=line.split()
    if len(p)<5: print(line.strip()); continue
    print(p[0],p[1],p[2],p[3],len(p[4]),'|',comp(p[4]))
