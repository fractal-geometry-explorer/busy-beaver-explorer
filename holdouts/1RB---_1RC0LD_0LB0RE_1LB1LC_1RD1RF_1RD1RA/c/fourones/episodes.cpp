// episodes: direct run from blank tape; lists the maximal step intervals ("episodes") during which three 1s in a
// row lie strictly right of the head, and counts how often C reads a 1 and how many 1s follow it.
// usage: episodes STEPS
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int main(int c,char**v){ long long N=atoll(v[1]);
 int L=1<<24; vector<char> t(L,0); long long p=L/2,lo=p; int s=0; set<long long> T; long long last=-1000000,steps=0,start=0; int nep=0; long long maxgap=0; long long c1=0; int maxr=0;
 for(long long i=0;i<N;i++){ int r=t[p]; if(s==0&&r==1){printf("HALT at %lld\n",i);return 0;}
  if(s==2&&r==1){ c1++; int k=0; while(t[p+1+k])k++; if(k>maxr)maxr=k; }
  if(!T.empty()){ long long m=*T.rbegin(); if(m>p){ if(i-last>1000){ if(nep) printf("  episode %d: steps %lld..%lld, %lld steps with 111 right of head, max distance %lld\n",nep,start,last,steps,maxgap); nep++; start=i; steps=0; maxgap=0;
        printf("episode %d starts at step %lld, head %lld cells from the left end: ",nep,i,p-lo); for(long long q=max(lo,p-12);q<=m+8;q++){ if(q==p)printf("[%c>",'A'+s); putchar('0'+t[q]); if(q==p)putchar(']'); } puts(""); }
      last=i; steps++; maxgap=max(maxgap,m-p); } }
  int w=W[s][r]; if(w!=r){ t[p]=w; for(long long q=p-2;q<=p;q++){ if(t[q]&&t[q+1]&&t[q+2]) T.insert(q); else T.erase(q);} }
  p+=Mv[s][r]; s=S[s][r]; if(p<lo)lo=p; }
 if(nep) printf("  episode %d: steps %lld..%lld, %lld steps, max distance %lld\n",nep,start,last,steps,maxgap);
 printf("no halt in %lld steps; C read a 1 %lld times, at most %d further 1s to its right\n",N,c1,maxr); }
