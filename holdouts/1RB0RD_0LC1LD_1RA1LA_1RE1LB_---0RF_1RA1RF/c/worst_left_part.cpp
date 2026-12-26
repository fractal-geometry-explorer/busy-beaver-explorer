// Which left part of N cells (no 00, blank further left) makes the block at the right end lose most?  Hill climb; the block starts with 400 or 401
// cells and the tail 0101111.  The answer is a lower limit for the worst case.   ./worst_left_part N STEPS SECONDS PATIENCE SEED
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8;
static const signed char Tw[6][2]={{1,0},{0,1},{1,1},{1,1},{9,0},{1,1}},Tm[6][2]={{1,1},{-1,-1},{1,-1},{1,-1},{0,1},{1,1}},Tn[6][2]={{1,3},{2,3},{0,0},{4,1},{0,5},{0,5}};
struct Sim{vector<u8>t;int best;long bestt;
 // block size tracked at arrivals of B/D/A... : first zero left of a mark cell inside the block
 int run(const string&w,int N0,long S,int bail){int off=6000;int n=w.size();t.assign(off+n+1+N0+7+12000,0);for(int i=0;i<n;i++)t[off+i]=w[i]-'0';int b=off+n+1;for(int i=0;i<N0;i++)t[b+i]=1;const char*tl="0101111";for(int i=0;i<7;i++)t[b+N0+i]=tl[i]-'0';
  int h=b-1,q=1;int s=b,e=b+N0; // block [s,e)
  best=0;bestt=0;int hiN=N0; 
  int lo=off;
  for(long k=0;k<S;k++){int c=t[h];if(Tw[q][c]==9){best=9999;return best;}
   int p=h;t[h]=Tw[q][c];h+=Tm[q][c];q=Tn[q][c];if(h<5||h>(int)t.size()-5)break;
   if(p==s&&!t[p]){s=p+1;int N=e-s;if(N0-N>best){best=N0-N;bestt=k;if(e-s<30)return best;}}
   if(p>=e-1&&p>=s+10&&h>=e){ // tail zone: recompute e when leaving happens below
   }
   if(h==e-1&&p==e){while(t[e])e++;while(!t[e-1])e--;}
  }
  return best;}
};
int main(int c,char**v){mt19937_64 r(atoi(v[5]));int n=atoi(v[1]);long S=atof(v[2]);int secs=atoi(v[3]),ch=atoi(v[4]);Sim s;auto t0=time(0);
 auto rnd=[&](int n){string w;while((int)w.size()<n){w+=(!w.empty()&&w.back()=='0')||r()%5<3?'1':'0';}w.back()='1';return w;};
 int B=-1;string bw;long bt=0;
 while(time(0)-t0<secs){string x=rnd(n);int f=max(s.run(x,400,S,0),s.run(x,401,S,0));int fail=0;while(fail<ch&&time(0)-t0<secs){string y=x;int m=r()%4;
   if(m==0)y[r()%n]^=1;else if(m==1){int a=r()%n,b=r()%n,l=1+r()%(n/2);for(int i=0;i<l&&a+i<n&&b+i<n;i++)y[a+i]=x[b+i];}else if(m==2){int a=r()%n;y.erase(a,1);y.insert(r()%n,1,'0'+r()%2);}else{int k=1+r()%4;while(k--)y[r()%n]^=1;}
   y[n-1]='1';bool ok=1;for(int i=1;i<n;i++)if(y[i]=='0'&&y[i-1]=='0')ok=0;if(!ok)continue;
   int a=s.run(y,400,S,0);long ta=s.bestt;int g=s.run(y,401,S,0);if(a>g)g=a;else ta=s.bestt;if(g>=f){if(g>f)fail=0;f=g;x=y;if(g>B){B=g;bw=y;bt=ta;}}fail++;}}
 printf("n=%d S=%g max loss %d at step %ld  %s\n",n,(double)S,B,bt,bw.c_str());}
