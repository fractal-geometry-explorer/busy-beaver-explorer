#include "forced.h"
int main(){ mt19937 g(1);
 for(int m: {10,20,40,80}) for(int w:{0,1,2,3,6,12,30,-1}){ int lo=1<<30,bad=0; int K[6]={1,3,10,30,100,300}; double wm[6]; for(auto&x:wm)x=1e9; double avg=0;ll c=0;
  int runs=200; for(int r=0;r<runs;r++){ int N=30*m; vector<int>T(N),o; for(auto&t:T) t=m+(w<0?(g()%8==0?g()%(2*m):0):g()%(w+1));
   bool ok=runf(m,g()%8,T,o); if(!ok)bad++; int s0=2*m; vector<double> A(o.size()+1,0); for(size_t i=0;i<o.size();i++)A[i+1]=A[i]+o[i];
   for(size_t i=s0;i+(ok?0:1)<o.size();i++){lo=min(lo,o[i]);avg+=o[i];c++; for(int k=0;k<6;k++) if(i+K[k]<=o.size()-(ok?0:1)) wm[k]=min(wm[k],(A[i+K[k]]-A[i])/K[k]);}}
  printf("m %d w %d: bad %d  min payoff-m %d  mean-m %.2f | min window avg - m:",m,w,bad,lo-m,avg/c-m); for(int k=0;k<6;k++)printf(" k%d %.2f",K[k],wm[k]-m); puts("");fflush(stdout);} }
