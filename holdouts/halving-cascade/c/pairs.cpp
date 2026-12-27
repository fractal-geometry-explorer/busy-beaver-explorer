// k doubled cells on alternating ground, every order of arriving sweeps (two phases each), far right end reflecting:
// breadth-first search for a halt.  g++ -O2 -o pairs pairs.cpp; ./pairs K MAXGAP DEPTH   (README section 7)
#include <bits/stdc++.h>
using namespace std; const int N=64;
int wr[12],mv[12],nx[12]; 
typedef unsigned long long u64;
// returns 0 ok,1 halt,2 long
int run(u64&t,int x,int&nout,int&outs,int src){ int v=t&1,s,p=0; nout=0; outs=0; 
 if(src==0){ s= v?(x?2:1):(x?0:1);} else { s= v?(x?0:5):(x?5:0);} int cnt=0;
 while(1){ if(p<0)return 0; if(p>=N){ int vN=(t>>(N-1))&1; outs|= (s&7)<<(3*min(nout,9)); nout++; if(src==0) s=vN==0?5:0; else s=-1; p=N-1; if(s<0)return 3; continue;}
  int i=2*s+((t>>p)&1); if(nx[i]<0)return 1; if(++cnt>200000)return 2; if(wr[i])t|=1ull<<p; else t&=~(1ull<<p); p+=mv[i]; s=nx[i]; } }
string show(u64 t){ string r; for(int i=0;i<N-1;i++) if(((t>>i)&1)==((t>>(i+1))&1)) r+=string((t>>i)&1?"+":"-")+to_string(i)+" "; return r; }
u64 make(vector<int> pos,int v0){ u64 t=0; int v=v0; for(int i=0;i<N;i++){ if(v)t|=1ull<<i; if(!binary_search(pos.begin(),pos.end(),i)) v=1-v; } return t; }
int main(int c,char**a){ const char*m="1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF"; int k=atoi(a[1]),gmax=atoi(a[2]),D=atoi(a[3]);
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3;int i=2*s+r; if(p[2]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R'?1:-1;nx[i]=p[2]-'A';}
 int C=28; vector<int> g(k-1,1); 
 while(1){ vector<int> pos={C}; for(int x:g)pos.push_back(pos.back()+x);
  for(int v0=0;v0<2;v0++){ u64 t0=make(pos,v0); unordered_map<u64,string> seen; vector<u64> q={t0}; seen[t0]=""; string halt; int md=0; int edge=0;
   for(int d=0;d<D&&halt.empty();d++){ vector<u64> nq; for(u64 t:q){ for(int x=0;x<2;x++){ u64 r=t; int no,o; int e=run(r,x,no,o,0); if(e==1){halt=seen[t]+char('0'+x);break;} if(e==2){puts("long");continue;} if(seen.count(r))continue; 
       int lo=-1,hi=0,nd=0; for(int i=0;i<N-1;i++)if(((r>>i)&1)==((r>>(i+1))&1)){if(lo<0)lo=i;hi=i;nd++;} if(nd&&(lo<4||hi>N-5)){edge++;continue;} md=max(md,nd); seen[r]=seen[t]+char('0'+x); nq.push_back(r);} if(!halt.empty())break; } q=nq; if(q.empty())break; }
   printf("start %s: states %zu maxdef %d edge %d %s\n",show(t0).c_str(),seen.size(),md,edge,halt.empty()?"no halt":("HALT "+halt).c_str()); }
  int i=0; while(i<k-1&&++g[i]>gmax){g[i]=1;i++;} if(i==k-1)break; } }
