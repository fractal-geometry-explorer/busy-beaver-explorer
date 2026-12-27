#define main model_main
#include "c2model.cpp"
#undef main
#include <random>
// How close calls come to a halt.  For N random n of each size b = 16, 20, ..., 60 bits: A = (first block + 2) at
// every state  a x | ...  at the blank end (the form whose first block is halved on the route to a halt), and the
// share of calls whose smallest A is below 2^2, 2^4, ...  A halt needs A down to about 2.
//   c2near SEED N
int main(int argc,char**argv){ std::mt19937_64 g(atoi(argv[1])); long long N=atoll(argv[2]);
  for(int b=16;b<=60;b+=4){ long long cnt[64]={0}; long long tot=0;
    for(long long i=0;i<N;i++){ ll n=((ll)1<<(b-1))+(ll)(g()%((unsigned long long)1<<(b-1)));
      S s=ev2(V(1,n-1)); ll amin=(ll)1<<62;
      for(int k=0;k<1000000;k++){ s=step(s); if(s.kind==HALT||s.kind==UNKNOWN){printf("STOP %lld\n",n);break;}
        if(s.kind==EV2&&s.L.size()==1)break;
        if(s.kind==P&&s.L.empty()&&s.K==0&&!s.R.empty()&&s.R[0]==BAR){ ll A=s.m+1; if(A<amin)amin=A; } }
      tot++; if(amin<((ll)1<<62)){ int lg=0; while(((ll)1<<(lg+1))<=amin)lg++; cnt[lg]++; } }
    printf("b=%d:",b); long long cum=0; for(int l=0;l<b;l++){cum+=cnt[l]; if(l%2==1&&l<=b-3)printf(" <2^%d:%.2e",l+1,(double)cum/tot);} printf("\n"); fflush(stdout);} }
