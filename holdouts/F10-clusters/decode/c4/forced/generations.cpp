#include "forced.h"
#include <chrono>
// input T>=m free (up to m+B); apply the generation map F K times; climb the lowest entry of generation K
int main(int c,char**v){int m=atoi(v[1]),K=atoi(v[2]),B=atoi(v[3]);double sec=atof(v[4]);mt19937 g(atoi(v[5]));int N=atoi(v[6]);
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<int> gm(K+1,1<<30);double best=1e9;vector<int>bT;int br=0;long cnt=0;
 auto ev=[&](const vector<int>&T,int r,double&score){vector<int>a=T,o;for(int k=1;k<=K;k++){if(!runf(m,r,a,o)){score=-1e6;gm[k]=-999;return;}int mn=1<<30;for(int x:o)mn=min(mn,x-m);gm[k]=min(gm[k],mn);a=o;}
   vector<int>s=a;sort(s.begin(),s.end());score=(s[0]-m)+0.1*(s[1]-m)+0.03*(s[2]-m)+0.01*(s[3]-m);};
 while(el()<sec){vector<int>T(N);int mode=g()%3;for(auto&t:T)t=m+(mode==0?g()%3:mode==1?(g()%4==0?g()%(B+1):0):g()%(B+1));int r=g()%10;double cur;ev(T,r,cur);double temp=1;int st=0;
  while(el()<sec&&st<2500){auto U=T;int rr=g()%40==0?g()%10:r;int k=g()%6,i=g()%N;if(k==0)U[i]=m;else if(k==1)U[i]=m+g()%(B+1);else if(k==2)U[i]=max(m,U[i]+(int)(g()%5)-2);else if(k==3){int L=2+g()%8,j=g()%N;for(int q=0;q<L&&i+q<N&&j+q<N;q++)U[i+q]=T[j+q];}else if(k==4){U.erase(U.begin()+i);U.push_back(m);}else{U.insert(U.begin()+i,m+g()%4);U.pop_back();}
   double x;ev(U,rr,x);cnt++;if(x<=cur||exp((cur-x)/temp)*4294967295.0>g()){if(x<cur)st=0;else st++;T=U;r=rr;cur=x;}else st++;temp=max(0.05,temp*0.998);if(x<best){best=x;bT=U;br=r;}}}
 printf("m %d B %d N %d, %ld runs, climbing gen %d: lowest payoff minus m by generation:",m,B,N,cnt,K);for(int k=1;k<=K;k++)printf(" %d",gm[k]);puts("");
 if(c>7){printf(" r %d T:",br);for(int t:bT)printf(" %d",t-m);puts("");vector<int>a=bT,o;for(int k=1;k<=K;k++){runf(m,br,a,o);printf(" g%d:",k);for(int t:o)printf(" %d",t-m);puts("");a=o;}}}
