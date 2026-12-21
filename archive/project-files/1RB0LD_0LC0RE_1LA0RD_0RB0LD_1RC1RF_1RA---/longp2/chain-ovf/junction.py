import sys
src=open('/tmp/w/rr/realkinds.py').read()
src=src.replace("    clean=all(","    if li in WANT:\n        j=[j for j,k in enumerate(out) if k is None or k[0]][0]\n        e0=ends[max(0,j-6)]; e1=ends[min(len(ends)-1,j+5)]\n        print(li,j,'pre ',' '.join(pre[ends[x-1]-lo+1:ends[x]-lo+1] for x in range(max(1,j-6),min(len(ends),j+6))))\n        print(li,j,'post',' '.join(''.join(str(tape.get(c,0)) for c in range(ends[x-1]+1,ends[x]+1)) for x in range(max(1,j-6),min(len(ends),j+6))))\n        print('   kinds',out[max(1,j-6):j+6])\n    clean=all(")
src=src.replace("for k,v in sorted(res.items(),key=str): print(v,k)","")
src=src.replace("for x in bad[:20]: print(x)","")
WANT={168,243,266,317,323,327,374,446}
exec(src)
