// Hill climb for the lowest payoff in generation K, X >= M, scored on generations G..K together (deeper generations weigh more).
// usage: late M G K N SEC SEED
#include "forced.h"
#include <chrono>
int main(int c,char**v){int M=atoi(v[1]),G=atoi(v[2]),K=atoi(v[3]),N=atoi(v[4]);double sec=atof(v[5]);mt19937_64 g(atoi(v[6]));auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<int> gl(K+1,99);long runs=0;int rst=0;
 // positions 7.. only: the first entries come from the flat starting queue and climb on their own; allow a shift of 12 per generation
 auto ev=[&](const vector<int>&x,int r){vector<int>a=x,o;for(auto&t:a)t+=M;runs++;double sc=0,w=1;for(int k=1;k<=K;k++){if(!runf(M,r,a,o)){gl[k]=-99;return -1e9;}int s[4]={99,99,99,99};for(size_t i=0;i<o.size();i++){int d=o[i]-M;gl[k]=min(gl[k],d);if((int)i<7*k)continue;for(int j=0;j<4;j++)if(d<s[j]){for(int q=3;q>j;q--)s[q]=s[q-1];s[j]=d;break;}}
    if(k>=G){sc+=w*(s[0]+0.3*s[1]+0.1*s[2]+0.05*s[3]);w*=2;}a=o;}return sc/w;};
 auto rv=[&]{int z=g()%4;return z<2?(int)(g()%3):z==2?(int)(g()%8):(int)(g()%26);};
 while(el()<sec){rst++;vector<int>x(N);for(auto&t:x)t=g()%2?0:rv();int r=g()%10;double cur=ev(x,r),T=1.0;int st=0;while(el()<sec&&st<3000){auto y=x;int rr=g()%50==0?g()%10:r;int k=1+(g()%3==0);while(k--){int i=g()%N;switch(g()%6){case 0:y[i]=0;break;case 1:y[i]=rv();break;case 2:y[i]=max(0,y[i]+(int)(g()%7)-3);break;case 3:y.erase(y.begin()+i);y.push_back(0);break;case 4:y.insert(y.begin()+i,rv());y.pop_back();break;case 5:{int L=2+g()%25,j=g()%N;for(int q=0;q<L&&i+q<N&&j+q<N;q++)y[i+q]=x[j+q];}}}
   double s=ev(y,rr);if(s<=cur||exp((cur-s)/T)*1.8446744e19>(double)g()){if(s<cur)st=0;else st++;x=y;r=rr;cur=s;}else st++;T=max(0.05,T*0.999);}}
 printf("M %d (mod 3: %d) climbing generations %d-%d, N %d, runs %ld, restarts %d, lowest by generation:",M,M%3,G,K,N,runs,rst);for(int k=1;k<=K;k++)printf(" %d",gl[k]);puts("");}
