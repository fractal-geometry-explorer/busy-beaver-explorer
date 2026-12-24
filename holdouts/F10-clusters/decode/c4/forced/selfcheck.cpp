// Feed every visit its own payoff and compare with the front blocks of the real run.  usage: selfcheck SEED LOG N
// SEED: "visit npairs n z n z ..." written by selfcheck_seed.py; LOG: qsim2 mode 2
#include "forced.h"
int main(int c,char**v){FILE*s=fopen(v[1],"r");int v0,k;if(!s||fscanf(s,"%d %d",&v0,&k)!=2)return 1;Q q;vector<P>L(k);for(auto&p:L){if(fscanf(s,"%d %d",&p.n,&p.z)!=2)return 1;if(p.z==9)p.z=INF;}for(int i=k;i--;)q.R.push_back(L[i]);
 FILE*f=fopen(v[2],"r");char B[400];ll a,n1;int ok=0,N=atoi(v[3]);while(fgets(B,400,f)&&ok<N){sscanf(B,"%lld %lld",&a,&n1);if(a<v0)continue;int T=q.front();if(2*T-1!=n1){printf("mismatch at visit %lld\n",a);return 1;}ok++;q.pop();q.trips(T);}
 printf("%d visits agree from visit %d\n",ok,v0);}
