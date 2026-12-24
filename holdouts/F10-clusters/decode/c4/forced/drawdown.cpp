#include "forced.h"
#include <chrono>
// climb M D SEC SEED N : input windows sum(T-M)>=-D ; maximise output drawdown at levels M+g
static int proj(vector<int>&T,int m,int D){int s=0;for(auto&t:T){if(t<1)t=1; s=min(0,s+t-m); if(s<-D){t+=-D-s;s=-D;}}return 0;}
static double dd(const vector<int>&o,int s0,double lev){double s=0,b=0;for(size_t i=s0;i<o.size();i++){s=min(0.0,s+o[i]-lev);b=min(b,s);}return -b;}
int main(int c,char**v){int m=atoi(v[1]),D=atoi(v[2]);double sec=atof(v[3]);mt19937 g(atoi(v[4]));int N=atoi(v[5]);double G=c>6?atof(v[6]):0.5;
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double best=-1;vector<int>bT;int bres=0;double gb[4]={-1,-1,-1,-1};double lev[4]={0,0.5,1,1.5};
 while(el()<sec){ vector<int>T(N),o;int w=1+g()%6;for(auto&t:T)t=m+(int)(g()%(2*w+1))-w;proj(T,m,D);int res=g()%10;double cur=-1;double temp=1.5;int stall=0;
  while(el()<sec&&stall<4000){auto U=T;int r=res;int k=g()%7;int i=g()%N;
    if(k==0)U[i]+=1+g()%3;else if(k==1)U[i]-=1+g()%3;else if(k==2){int j=min(N-1,i+1+(int)(g()%6));int d=(int)(g()%7)-3;U[i]+=d;U[j]-=d;}else if(k==3){int L=2+g()%8;int j=g()%N;for(int q=0;q<L&&i+q<N&&j+q<N;q++)U[i+q]=T[j+q];}
    else if(k==4){U.erase(U.begin()+i);U.push_back(m);}else if(k==5){U.insert(U.begin()+i,m+(int)(g()%7)-3);U.pop_back();}else {U[i]=m+g()%25;}
    if(g()%50==0)r=g()%10; proj(U,m,D);bool ok=runf(m,r,U,o);if(!ok){printf("ABNORMAL m %d D %d\n",m,D);for(int t:U)printf("%d ",t);puts("");return 0;}
    double x=dd(o,m,m+G);for(int q=0;q<4;q++)gb[q]=max(gb[q],dd(o,m,m+lev[q]));
    if(x>=cur||exp((x-cur)/temp)*4294967295.0>g()){if(x>cur)stall=0;T=U;res=r;cur=x;}else stall++; temp=max(0.15,temp*0.9997);
    if(x>best){best=x;bT=U;bres=r;}}
 }
 printf("m %d D %d N %d G %.2f: worst output drawdown at m+0: %.1f  m+0.5: %.1f  m+1: %.1f  m+1.5: %.1f\n",m,D,N,G,gb[0],gb[1],gb[2],gb[3]);
 if(c>7){printf("res %d T:",bres);for(int t:bT)printf(" %d",t-m);vector<int>o;runf(m,bres,bT,o);printf("\nout:");for(int t:o)printf(" %d",t-m);puts("");}
}
