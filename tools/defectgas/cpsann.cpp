// cpsann: n-gram closed position set with a marked blank ('_' = never visited) in which every cell on the edge side
// of the head also carries the state of an automaton that has read the tape from the edge up to that cell: the
// *kill vector* (for each head state s: does a head arriving on this cell in state s, moving toward the edge, halt
// before it next moves away from the edge?).  The vector of a cell is a function of the cell and of the vector of
// the cell before it, so the labels are a function of the real tape and the set stays an over-approximation.
// 0 halting configurations = the machine never halts from blank tape.
// With FROM > 0 the closure starts from the real configuration after FROM steps (its windows seed the n-gram sets),
// which keeps the small tapes of the first steps out of the abstraction; the steps before are a plain run.
// usage: cpsann MACHINE SIDE(L|R) NL NR [limit=30000000] [plain=0] [FROM=0] [P=1]
// P > 1: every window also carries the head position modulo P (absolute cells), another refinement that is a function of the run.
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],S[6][2],H[6][2];
int stepvec(int prev,int c){ int out=0; for(int s=0;s<6;s++){ int b; if(H[s][c]) b=1; else b= D[s][c]<0 ? (prev>>S[s][c])&1 : 0; out|=b<<s; } return out; }
int main(int argc,char**argv){ string m=argv[1]; bool right=argv[2][0]=='R'; int NL=atoi(argv[3]),NR=atoi(argv[4]); size_t limit=argc>5?atoll(argv[5]):30000000; int plain=argc>6?atoi(argv[6]):0;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=(t[1]=='R'?1:-1)*(right?-1:1);S[i][r]=t[2]-'A';}
  int q0=0; for(;;){ int n=stepvec(q0,0); if(n==q0)break; q0=n; } if(plain)q0=0;
  // left symbol: byte = 1 + c*64 + q  (c: 0,1, 2 = blank); right symbol: '0','1','_'
  auto LS=[&](int c,int q){ return (char)(1+c*64+q); };
  string L0(NL,LS(2,q0)), R0(NR,'_');
  unordered_set<string> LG,RG,C; unordered_map<string,vector<char>> LX; // LX: G[1:] -> first symbols
  vector<string> todo; size_t halts=0; string firstHalt;
  auto key=[&](const string&L,int s,char c,const string&R,int pos){ string k=L; k+=(char)('A'+s); k+=c; k+=R; k+=(char)('a'+pos); return k; };
  auto tag=[&](const string&w,int pos){ string k=w; k+=(char)('a'+pos); return k; };
  auto addL=[&](const string&L,int pos){ if(LG.insert(tag(L,pos)).second){ LX[tag(L.substr(1),pos)].push_back(L[0]); return true;} return false; };
  long long FROM=argc>7?(long long)atof(argv[7]):0; int P=argc>8?atoi(argv[8]):1;
  for(int i=0;i<P;i++){ addL(L0,i); RG.insert(tag(R0,i)); }
  if(FROM==0){ string k=key(L0,0,'_',R0,0); C.insert(k); }
  else { long TL=1L<<27; vector<signed char> t(TL,-1); long p=TL/2,lo=p,hi=p; int st=0;
    for(long long n=0;n<FROM;n++){ int r=t[p]==1; if(H[st][r]){printf("halts before FROM\n");return 1;} t[p]=W[st][r]; int d=D[st][r]; st=S[st][r]; p+=d; if(p<lo)lo=p; if(p>hi)hi=p; }
    // annotated cells from lo-NL .. hi+NR
    auto cell=[&](long x){ return t[x]<0?2:(int)t[x]; };
    vector<char> ann; long base=lo-NL-1; int q=q0; for(long x=base;x<=hi+1;x++){ int c=cell(x); if(c!=2) q=plain?0:stepvec(q,c); else q=q0; ann.push_back(LS(c,q)); }
    // note: a never-visited cell right of the head has no label use; labels are only read on the left of the head
    for(long x=lo-1;x<=hi+1;x++){ string L; for(long y=x-NL;y<x;y++) L+=ann[y-base]; addL(L,(int)(((x-TL/2)%P+P)%P)); }
    for(long x=lo-1;x<=hi+1;x++){ string R; for(long y=x+1;y<=x+NR;y++){ int c=(y>hi+1||y<lo-1)?2:cell(y); R+= c==2?'_':(char)('0'+c); } RG.insert(tag(R,(int)(((x-TL/2)%P+P)%P))); }
    string L; for(long y=p-NL;y<p;y++) L+=ann[y-base]; string R; for(long y=p+1;y<=p+NR;y++){ int c=cell(y); R+= c==2?'_':(char)('0'+c); }
    int c=cell(p); C.insert(key(L,st,c==2?'_':(char)('0'+c),R,(int)(((p-TL/2)%P+P)%P))); }
  bool changed=true; int rounds=0;
  while(changed){ changed=false; rounds++; todo.assign(C.begin(),C.end()); halts=0;
    while(!todo.empty()){ string k=todo.back(); todo.pop_back(); string L=k.substr(0,NL); int s=k[NL]-'A'; char c=k[NL+1]; string R=k.substr(NL+2,NR); int pos=k[NL+2+NR]-'a';
      int cv= c=='1'?1:0; if(H[s][cv]){ halts++; if(firstHalt.empty())firstHalt=k; continue; }
      int w=W[s][cv],d=D[s][cv],ns=S[s][cv];
      if(d>0){ if(addL(L,pos))changed=true; int np=(pos+1)%P; int ql=((unsigned char)L[NL-1]-1)%64; string nL=L.substr(1)+LS(w,plain?0:stepvec(ql,w));
        for(char z:{'0','1','_'}){ string nR=R.substr(1)+z; bool ok=RG.count(tag(nR,np)); if(!ok&&R[NR-1]=='_'&&z=='_'){ ok=true; for(char x:nR) if(x!='_')ok=false; }
          if(ok){ string k2=key(nL,ns,R[0],nR,np); if(C.insert(k2).second)todo.push_back(k2); } } }
      else { if(RG.insert(tag(R,pos)).second)changed=true; int np=(pos+P-1)%P; string nR=string(1,(char)('0'+w))+R.substr(0,NR-1);
        auto it=LX.find(tag(L.substr(0,NL-1),np)); if(it!=LX.end()){ auto v=it->second; int cl=((unsigned char)L[NL-1]-1)/64; char hc= cl==2?'_':(char)('0'+cl);
          for(char g:v){ string nL=string(1,g)+L.substr(0,NL-1); string k2=key(nL,ns,hc,nR,np); if(C.insert(k2).second)todo.push_back(k2); } } }
      if(C.size()>limit){ printf("NL=%d NR=%d: limit (%zu configurations)\n",NL,NR,C.size()); return 2; } } }
  printf("NL=%d NR=%d P=%d%s: %zu configurations, %zu halting, %zu + %zu n-grams, %d rounds\n",NL,NR,P,plain?" plain":"",C.size(),halts,LG.size(),RG.size(),rounds);
  if(halts){ printf("  a halting configuration: "); for(int i=0;i<NL;i++){ int b=(unsigned char)firstHalt[i]-1; printf("%c",b/64==2?'_':'0'+b/64); } printf(" [%c] %c %s\n",firstHalt[NL],firstHalt[NL+1],firstHalt.substr(NL+2,NR).c_str()); }
  return halts?1:0; }
