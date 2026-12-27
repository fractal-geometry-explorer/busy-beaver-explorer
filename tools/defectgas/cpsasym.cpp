// cpsasym: n-gram closed position set with a marked blank ('_' = never visited, read as 0) and windows of different
// lengths on the two sides: NL cells on the left of the head, NR on the right.  SIDE R mirrors the machine first.
// usage: cpsasym MACHINE SIDE NL NR [limit=30000000] [from=0]   (from: seed with the real configuration at that step)
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],S[6][2],H[6][2]; int NL,NR; size_t LIMIT=30000000;
unordered_set<string> C,LG,RG,HALT; vector<string> todo;
inline void add(const string&k){ if(C.insert(k).second) todo.push_back(k); }
int main(int argc,char**argv){
  string m=argv[1]; bool mir=argv[2][0]=='R'; NL=atoi(argv[3]); NR=atoi(argv[4]); if(argc>5)LIMIT=atoll(argv[5]); long long from=argc>6?(long long)atof(argv[6]):0;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=(t[1]=='R'?1:-1)*(mir?-1:1);S[i][r]=t[2]-'A';}
  string bl(NL,'_'),br(NR,'_'); LG.insert(bl); RG.insert(br);
  if(from==0) add(bl+"A_"+br);
  else { long L=1L<<24; vector<char> tp(L,0); long p=L/2,lo=p,hi=p; int st=0; long long k=0;
    while(k<from){ int r=tp[p]; if(H[st][r]){printf("halts\n");return 1;} tp[p]=W[st][r]; int d=D[st][r]; st=S[st][r]; p+=d; k++; if(p<lo)lo=p; if(p>hi)hi=p; }
    auto g=[&](long x)->char{ return (x>=lo&&x<=hi)?('0'+tp[x]):'_'; };
    auto win=[&](long a,int len){ string s; for(int i=0;i<len;i++)s+=g(a+i); return s; };
    for(long a=lo-NL;a<=p-NL;a++)LG.insert(win(a,NL)); for(long a=p+1;a<=hi+1;a++)RG.insert(win(a,NR));
    add(win(p-NL,NL)+char('A'+st)+g(p)+win(p+1,NR)); }
  int rounds=0;
  while(true){ rounds++; size_t a=LG.size(),b=RG.size(); todo.assign(C.begin(),C.end());
    while(!todo.empty()){ string cfg=move(todo.back()); todo.pop_back();
      string Lw=cfg.substr(0,NL); int s=cfg[NL]-'A'; char c0=cfg[NL+1]; string R=cfg.substr(NL+2); int r=c0=='1';
      if(H[s][r]){HALT.insert(cfg);continue;}
      char w='0'+W[s][r]; int d=D[s][r]; char ns='A'+S[s][r];
      if(d==1){ LG.insert(Lw); string nL=Lw.substr(1)+w; for(char z:{'0','1','_'}){ if(R.back()=='_'&&z!='_')continue; string nR=R.substr(1)+z; if(RG.count(nR)) add(nL+ns+R[0]+nR); } }
      else { RG.insert(R); string nR=string(1,w)+R.substr(0,NR-1); for(char z:{'0','1','_'}){ if(Lw[0]=='_'&&z!='_')continue; string nL=string(1,z)+Lw.substr(0,NL-1); if(LG.count(nL)) add(nL+ns+Lw.back()+nR); } }
      if(C.size()>LIMIT){ printf("limit reached (%zu configurations, %zu left, %zu right grams)\n",C.size(),LG.size(),RG.size()); return 2; } }
    fprintf(stderr,"round %d: %zu configs %zu L %zu R %zu halting\n",rounds,C.size(),LG.size(),RG.size(),HALT.size());
    if(a==LG.size()&&b==RG.size())break; }
  printf("%zu configurations, %zu left %d-grams, %zu right %d-grams, %zu halting\n",C.size(),LG.size(),NL,RG.size(),NR,HALT.size());
  int k=0; for(auto&h:HALT) if(k++<6) printf("  halting: %s\n",h.c_str());
  if(HALT.empty()) printf("CLOSED WITHOUT A HALT\n");
}
