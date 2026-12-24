#include "forced.h"
// all periodic inputs of period <=P with entries m-A..m+B: long-run mean input vs mean output
int main(int c,char**v){int m=atoi(v[1]),P=atoi(v[2]),A=atoi(v[3]),B=atoi(v[4]);int W=A+B+1;struct R{double gain,in;vector<int>p;};vector<R> all;
 for(int per=1;per<=P;per++){long tot=1;for(int i=0;i<per;i++)tot*=W;for(long x=0;x<tot;x++){vector<int>p;long y=x;for(int i=0;i<per;i++){p.push_back(int(y%W)-A);y/=W;}
   bool canon=true;for(int r=1;r<per&&canon;r++)for(int i=0;i<per;i++){int a=p[i],b=p[(i+r)%per];if(b<a){canon=false;break;}if(b>a)break;}if(!canon)continue;
   int N=9*m;vector<int>T(N),o;double in=0;for(int q:p)in+=q;in/=per;for(int i=0;i<N;i++)T[i]=m+p[i%per];if(!runf(m,2,T,o)){all.push_back({-99,in,p});continue;}double s=0;int n=0;for(int i=N-120;i<N;i++){s+=o[i]-m;n++;}all.push_back({s/n-in,in,p});}}
 sort(all.begin(),all.end(),[](const R&a,const R&b){return a.gain<b.gain;});int neg=0;for(auto&r:all)neg+=r.gain<-0.02;printf("m %d: %zu patterns, %d with output mean below input mean\n",m,all.size(),neg);
 for(size_t i=0;i<all.size()&&i<14;i++){printf(" gain %.2f in %.2f :",all[i].gain,all[i].in);for(int q:all[i].p)printf(" %d",q);puts("");}}
