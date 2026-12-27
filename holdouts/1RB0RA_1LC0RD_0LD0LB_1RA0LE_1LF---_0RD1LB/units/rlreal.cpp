#include <bits/stdc++.h>
using namespace std;
int n,K; int W[6][2],D[6][2],S[6][2];
struct Sym{char c; long long m;};  // c: '0','1','Z', or 'p'/'q' block with top bit 0/1 and exact count m
typedef vector<Sym> Stk;
bool lit(char c){return c=='0'||c=='1';} char fl(char c){return c=='0'?'1':'0';}
int bt(char b){return b=='q';}
void push(Stk& s,char c){
  if(c=='0'&&s.back().c=='Z')return;
  s.push_back({c,0}); size_t N=s.size(); size_t r=1; while(r<N&&r<5&&lit(s[N-1-r].c)&&s[N-1-r].c!=s[N-r].c) r++;
  if(r==4){ if(N>=5 && !lit(s[N-5].c) && s[N-5].c!='Z' && bt(s[N-5].c)!=s[N-4].c-'0'){ long long m=s[N-5].m+1; s.resize(N-5); s.push_back({c=='0'?'p':'q',m}); }
    else { s.resize(N-4); s.push_back({c=='0'?'p':'q',1}); } }
}
char pop(Stk& s){ Sym t=s.back(); if(t.c=='Z')return '0'; s.pop_back(); if(lit(t.c))return t.c;
  char b='0'+bt(t.c); if(t.m>1) s.push_back({t.c,t.m-1}); s.push_back({fl(b),0}); s.push_back({b,0}); s.push_back({fl(b),0}); return b; }
unordered_set<string> Gs[2];
inline char ab(const Sym& x){ if(lit(x.c)||x.c=='Z')return x.c; long long c=min<long long>(x.m,K); return 'a'+(c-1)*2+bt(x.c); }
void rec(int sd,Stk& s,int depth){ size_t N=s.size(); for(int d=0;d<=depth;d++){ if(N<(size_t)(d+n)) break; string w; for(int i=0;i<n;i++) w.push_back(ab(s[N-1-d-i])); Gs[sd].insert(w);} }
int main(int argc,char**argv){
  const char*Mc=argv[1]; n=atoi(argv[2]); K=atoi(argv[3]); long long NS=atof(argv[4]); long long from=argc>5?atof(argv[5]):0;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=Mc+7*i+3*r; if(t[2]=='-'){S[i][r]=-1;continue;} W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:0;S[i][r]=t[2]-'A';}
  Stk st[2]; st[0].push_back({'Z',0}); st[1].push_back({'Z',0}); int s=0,d=1;
  for(long long t=0;t<NS;t++){
    if(t==from){ // dump the abstract configuration as a start file line (to stderr)
      string L,R; for(int i=st[0].size()-1;i>=0;i--)L.push_back(ab(st[0][i])); for(int i=st[1].size()-1;i>=0;i--)R.push_back(ab(st[1][i]));
      fprintf(stderr,"%c %c %s %s\n",'A'+s,d?'>':'<',L.c_str(),R.c_str()); }
    int r=pop(st[d])-'0'; if(t>=from)rec(d,st[d],5); if(S[s][r]<0){printf("HALT\n");return 0;}
    int tg=1-D[s][r]; push(st[tg],'0'+W[s][r]); if(t>=from)rec(tg,st[tg],5); d=D[s][r]; s=S[s][r];
  }
  for(int sd=0;sd<2;sd++) for(auto&w:Gs[sd]) printf("G%d %s\n",sd,w.c_str());
  fprintf(stderr,"real grams L %zu R %zu\n",Gs[0].size(),Gs[1].size());
}
