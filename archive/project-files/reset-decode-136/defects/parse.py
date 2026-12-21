import sys,json
def parseR(s):
    # s: cells starting at R digit 0 (hub+5). template 111x ; resync on mismatch
    out=[];i=0
    while i+4<=len(s):
        w=s[i:i+4]
        if w[:3]=='111': out.append(w[3]); i+=4; continue
        # defect: find next index j>i where s[j:j+3]=='111' and s[j-1]=='0'
        j=i+1
        while j+3<=len(s) and not (s[j:j+3]=='111' and s[j-1]=='0'): j+=1
        out.append('['+s[i:j]+']'); i=j
    out.append('<'+s[i:]+'>')
    return ''.join(out)
def parseL(s):
    # s: cells left of hub, reading leftwards from hub-2: digit0 = cell hub-2; then 5-cell blocks x1011 reading from left->right
    return None
if __name__=='__main__':
    for l in sys.stdin:
        p=l.split(); t=p[0]; tape=p[-1]; hub=int(sys.argv[1]); lo=int(p[3]) if len(p)>4 else None
        tape=tape.replace('|','')
        print(t, parseR(tape[hub+5-lo:]).rstrip('0'))
