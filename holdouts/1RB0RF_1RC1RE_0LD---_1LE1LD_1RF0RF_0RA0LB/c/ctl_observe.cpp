// observe: run the real machine from step T0 to T1, compute the abstract configuration (q, window, sL, sR) at every
// step with the given DFAs, and report the first configuration of PATHFILE that never occurs.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_set>
#include <cstdint>
#include <array>
using namespace std;
static const int NS[6][2]={{1,5},{2,4},{3,-1},{4,3},{5,5},{0,1}};
static const int WR[6][2]={{1,0},{1,1},{0,1},{1,1},{1,0},{0,0}};
static const int MV[6][2]={{1,1},{1,1},{-1,1},{-1,-1},{1,1},{1,-1}};
struct D { int n, s; vector<int> d0, d1; void load(const char*fn){FILE*f=fopen(fn,"r");if(fscanf(f,"%d %d",&n,&s)!=2)exit(1);d0.resize(n);d1.resize(n);for(int i=0;i<n;i++)if(fscanf(f,"%d %d",&d0[i],&d1[i])!=2)exit(1);fclose(f);} int go(int st,int c){return st<0?-1:(c?d1[st]:d0[st]);} };
int main(int argc,char**argv){int K=atoi(argv[1]);D L,R;L.load(argv[2]);R.load(argv[3]);long long T0=atoll(argv[4]),T1=atoll(argv[5]);
 vector<array<unsigned long long,2>> path; FILE*pf=fopen(argv[6],"r"); int q;unsigned long long w;int sl,sr;
 while(fscanf(pf,"%d %llu %d %d",&q,&w,&sl,&sr)==4) path.push_back({w,((unsigned long long)q<<56)|((unsigned long long)(unsigned)sl<<28)|(unsigned)sr});
 unordered_set<unsigned long long> want; auto hk=[](unsigned long long a,unsigned long long b){return a*0x9E3779B97F4A7C15ULL^(b*0xC2B2AE3D27D4EB4FULL+(b>>29));};
 for(auto&p:path)want.insert(hk(p[0],p[1]));
 vector<char> seen(path.size(),0);
 const long N=16000000; vector<unsigned char> t(N,0); vector<int> ls(N,-2), rs(N,-2); long h=N/2; int st=0; long base=N/2-7000000, rbase=N/2+7000000;
 long lv=base, rv=rbase; ls[base]=L.s; rs[rbase]=R.s; // ls[x] = state after reading cells base+1..x ; rs[x] = after reading rbase-1 down to x
 int W=2*K+1; unsigned long long W1=(1ULL<<W)-1;
 for(long long i=0;i<T1;i++){int y=t[h];int ns=NS[st][y];if(ns<0){printf("halt\n");return 0;}t[h]=WR[st][y];if(h<=lv)lv=h-1;if(h>=rv)rv=h+1;h+=MV[st][y];st=ns;
  if(i+1<T0)continue;
  long a=h-K-1, b=h+K+1; while(lv<a){ls[lv+1]=L.go(ls[lv],t[lv+1]);lv++;} while(rv>b){rs[rv-1]=R.go(rs[rv],t[rv-1]);rv--;}
  int SL=ls[a], SR=rs[b]; if(SL<0||SR<0) continue;
  unsigned long long win=0; for(int j=0;j<W;j++) win|=(unsigned long long)t[h-K+j]<<j;
  unsigned long long kb=((unsigned long long)st<<56)|((unsigned long long)(unsigned)SL<<28)|(unsigned)SR;
  if(want.count(hk(win,kb))) for(size_t j=0;j<path.size();j++) if(path[j][0]==win&&path[j][1]==kb) seen[j]=1;}
 for(size_t j=0;j<path.size();j++) if(!seen[j]){printf("first unseen path index %zu of %zu\n",j,path.size());return 0;}
 printf("all seen\n");}
