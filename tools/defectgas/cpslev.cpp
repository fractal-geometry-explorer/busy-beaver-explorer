// cpslev: n-gram closed position set with a marked blank in which every cell on the edge side of the head carries a
// *level vector* computed from the edge outward.  For a head arriving on a cell in state s and moving toward the edge:
// level 0 = it halts before it next moves away from the edge; otherwise it either reaches never-visited tape without
// halting (level J = safe) or turns back at some cell y, and its level is 1 + the lowest level of any arrival on the
// cell before y, capped at J.  J = 1 is the kill vector.  The vector of a cell is a function of the cell and of the
// vector of the cell before it, so the labels are a function of the real tape and the set over-approximates the run.
// 0 halting configurations = the machine never halts (from blank tape, or from step FROM on).
// usage: cpslev MACHINE SIDE(L|R) NL NR J [limit=30000000] [FROM=0]
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],S[6][2],H[6][2]; int J; bool larr[6];
typedef array<signed char,6> V;
V stepvec(const V&prev,int c){ V o; int mn=J; for(int s=0;s<6;s++) if(larr[s]) mn=min(mn,(int)prev[s]);
  for(int s=0;s<6;s++){ if(H[s][c]) o[s]=0; else if(D[s][c]<0) o[s]=prev[S[s][c]]; else o[s]=min(J,1+mn); } return o; }
int main(int argc,char**argv){ string m=argv[1]; bool right=argv[2][0]=='R'; int NL=atoi(argv[3]),NR=atoi(argv[4]); J=atoi(argv[5]); size_t limit=argc>6?atoll(argv[6]):30000000; long long FROM=argc>7?(long long)atof(argv[7]):0;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=(t[1]=='R'?1:-1)*(right?-1:1);S[i][r]=t[2]-'A';}
  for(int i=0;i<6;i++)larr[i]=false; for(int i=0;i<6;i++)for(int r=0;r<2;r++) if(!H[i][r]&&D[i][r]<0) larr[S[i][r]]=true;
  if(getenv("LMASK")){ for(int i=0;i<6;i++)larr[i]=false; for(const char*q=getenv("LMASK");*q;q++)larr[*q-'A']=true; } // states counted in a cell's lowest level
  // blank cell: halting on never-visited tape is level 0; moving on toward the edge stays there; moving away is safe (J)
  V vb; for(int s=0;s<6;s++)vb[s]=J; for(int it=0;it<20;it++){ V n; for(int s=0;s<6;s++){ if(H[s][0]) n[s]=0; else if(D[s][0]<0) n[s]=vb[S[s][0]]; else n[s]=J; } vb=n; }
  map<V,int> vid; vector<V> vs; auto idof=[&](const V&v){ auto it=vid.find(v); if(it!=vid.end())return it->second; int id=vs.size(); vid[v]=id; vs.push_back(v); if(id>250){fprintf(stderr,"too many label states\n");exit(3);} return id; };
  int q0=idof(vb);
  auto LS=[&](int c,int q){ string s; s+=(char)('0'+c); s+=(char)(1+q); return s; }; // c: 0,1,2(blank)
  string L0; for(int i=0;i<NL;i++)L0+=LS(2,q0); string R0(NR,'_'); int LW=2*NL;
  unordered_set<string> LG,RG,C; unordered_map<string,string> par; bool tr=getenv("TRACE")!=nullptr; unordered_map<string,vector<string>> LX; vector<string> todo; size_t halts=0; string firstHalt;
  auto key=[&](const string&L,int s,char c,const string&R){ string k=L; k+=(char)('A'+s); k+=c; k+=R; return k; };
  auto addL=[&](const string&L){ if(LG.insert(L).second){ LX[L.substr(2)].push_back(L.substr(0,2)); return true;} return false; };
  addL(L0); RG.insert(R0);
  if(FROM==0) C.insert(key(L0,0,'_',R0));
  else { long TL=1L<<27; vector<signed char> t(TL,-1); long p=TL/2,lo=p,hi=p; int st=0;
    for(long long n=0;n<FROM;n++){ int r=t[p]==1; if(H[st][r]){printf("halts before FROM\n");return 1;} t[p]=W[st][r]; int d=D[st][r]; st=S[st][r]; p+=d; if(p<lo)lo=p; if(p>hi)hi=p; }
    auto cell=[&](long x){ return t[x]<0?2:(int)t[x]; };
    vector<string> ann; long base=lo-NL-1; int q=q0; for(long x=base;x<=hi+1;x++){ int c=cell(x); if(c!=2) q=idof(stepvec(vs[q],c)); else q=q0; ann.push_back(LS(c,q)); }
    for(long x=lo-1;x<=hi+1;x++){ string L; for(long y=x-NL;y<x;y++) L+=ann[y-base]; addL(L); }
    for(long x=lo-1;x<=hi+1;x++){ string R; for(long y=x+1;y<=x+NR;y++){ int c=(y>hi+1||y<lo-1)?2:cell(y); R+= c==2?'_':(char)('0'+c); } RG.insert(R); }
    string L; for(long y=p-NL;y<p;y++) L+=ann[y-base]; string R; for(long y=p+1;y<=p+NR;y++){ int c=cell(y); R+= c==2?'_':(char)('0'+c); }
    int c=cell(p); C.insert(key(L,st,c==2?'_':(char)('0'+c),R)); }
  bool changed=true; int rounds=0;
  while(changed){ changed=false; rounds++; todo.assign(C.begin(),C.end()); halts=0;
    while(!todo.empty()){ string k=todo.back(); todo.pop_back(); string L=k.substr(0,LW); int s=k[LW]-'A'; char c=k[LW+1]; string R=k.substr(LW+2);
      int cv= c=='1'?1:0; if(H[s][cv]){ halts++; if(firstHalt.empty())firstHalt=k; continue; }
      int w=W[s][cv],d=D[s][cv],ns=S[s][cv];
      if(d>0){ if(addL(L))changed=true; int ql=(unsigned char)L[LW-1]-1; string nL=L.substr(2)+LS(w,idof(stepvec(vs[ql],w)));
        for(char z:{'0','1','_'}){ string nR=R.substr(1)+z; bool ok=RG.count(nR); if(!ok&&R[NR-1]=='_'&&z=='_'){ ok=true; for(char x:nR) if(x!='_')ok=false; }
          if(ok){ string k2=key(nL,ns,R[0],nR); if(C.insert(k2).second){todo.push_back(k2); if(tr)par[k2]=k;} } } }
      else { if(RG.insert(R).second)changed=true; string nR=string(1,(char)('0'+w))+R.substr(0,NR-1);
        auto it=LX.find(L.substr(0,LW-2)); if(it!=LX.end()){ auto v=it->second; char cl=L[LW-2]; char hc= cl=='2'?'_':cl;
          for(auto&g:v){ string nL=g+L.substr(0,LW-2); string k2=key(nL,ns,hc,nR); if(C.insert(k2).second){todo.push_back(k2); if(tr)par[k2]=k;} } } }
      if(C.size()>limit){ printf("NL=%d NR=%d J=%d: limit (%zu configurations)\n",NL,NR,J,C.size()); return 2; } } }
  printf("NL=%d NR=%d J=%d: %zu configurations, %zu halting, %zu + %zu n-grams, %zu label states, %d rounds\n",NL,NR,J,C.size(),halts,LG.size(),RG.size(),vs.size(),rounds);
  if(halts){ printf("  a halting configuration: "); for(int i=0;i<NL;i++){ char b=firstHalt[2*i]; printf("%c",b=='2'?'_':b); } printf(" [%c] %c %s\n",firstHalt[LW],firstHalt[LW+1],firstHalt.substr(LW+2).c_str()); }
  if(halts&&tr){ vector<string> path; string k=firstHalt; while(true){ path.push_back(k); auto it=par.find(k); if(it==par.end())break; k=it->second; if(path.size()>100000)break; }
    int show=atoi(getenv("TRACE")); printf("path length %zu; last %d configurations (each cell: bit, then lowest level of any arrival there, . = safe):\n",path.size(),show);
    for(int i=min((int)path.size(),show)-1;i>=0;i--){ const string&k=path[i]; string o; for(int j=0;j<NL;j++){ char b=k[2*j]; int q=(unsigned char)k[2*j+1]-1; int mn=J; for(int s2=0;s2<6;s2++) if(larr[s2]) mn=min(mn,(int)vs[q][s2]); o+= b=='2'?'_':b; o+= mn>=J?'.':(char)('0'+mn); }
      printf("  %s[%c%c]%s\n",o.c_str(),k[LW],k[LW+1],k.substr(LW+2).c_str()); } }
  return halts?1:0; }
