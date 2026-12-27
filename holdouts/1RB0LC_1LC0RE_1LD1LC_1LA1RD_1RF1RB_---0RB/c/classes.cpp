// Every two-block tape R=[2B+D,B], D from -5 to 21, 3B+D+2 = 0 mod 4, B < 2^K: follow it to the next two-block tape.
// Classes B = p + q*u (q a power of 2, u >= 0) are run on affine lists and split when a parity depends on u;
// at q = 2^K the single member B = p is run on its own. Checks at u = 0 (hence for all u >= 0, slopes being
// positive): never a halt, every block index >= 1 stays >= 1 (so no 'bonus' pass and the total stays 0 mod 4).
// g++ -O2 -fopenmp -o classes classes.cpp && ./classes 100   (3 s; 120 takes about a minute)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <set>
using namespace std; typedef __int128 L; struct A{L a,b;};
struct Node{vector<A> R; L p; int K; long e;};
int main(int argc,char**argv){
 int KM=atoi(argv[1]); if(KM>120) return 1;
 int DS[]={0,8,16,-5,-4,-3,-2,-1,1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21};
 const int ND=27;
 #pragma omp parallel for schedule(dynamic)
 for(int di=0;di<ND;di++){ int D=DS[di]; vector<Node> st; set<int> out; map<int,long> open; long closed=0,single=0,small=0; int ml=0; long le=0; L smallmax=0;
  for(int p=0;p<4;p++) if((3*p+D+2)%4==0) st.push_back({{{2*p+D,8},{p,4}},p,2,0});
  long eras=0;
  while(!st.empty()){ Node x=st.back(); st.pop_back(); eras=x.e;
   for(;;){ int n=x.R.size(); A h[64]; A k={x.R[0].a+1,x.R[0].b}; int j=0; bool split=false;
     for(;;){ if(k.b&1){split=true;break;} if(!(k.a&1)) break; h[j++]={(k.a-1)/2,k.b/2}; if(j==n){ if(x.p>>25){printf("HALT D=%d\n",D);exit(1);} j=-1; break;} k=x.R[j]; }
     if(j<0){ small++; break; }
     if(split){ open[x.K]++; if(x.K==KM){ for(auto&r:x.R) r.b=0; single++; continue; }
       x.e=eras; Node y=x; L q=(L)1<<x.K; y.p+=q; for(auto&r:x.R) r.b*=2; for(auto&r:y.R){r.a+=r.b; r.b*=2;} x.K++; y.K++; st.push_back(y); continue; }
     h[j]={k.a/2,k.b/2}; vector<A> o; A none={-1,0}; auto g=[&](int i){return i<n?x.R[i]:none;};
     if(j==0){ A u=g(1),w=g(2); o.push_back({u.a+4+h[0].a,u.b+h[0].b}); o.push_back({w.a+h[0].a,w.b+h[0].b}); }
     else { o.push_back({h[0].a+2,h[0].b}); for(int i=1;i<j;i++) o.push_back({h[i].a+h[i-1].a+1+(i==1),h[i].b+h[i-1].b});
       A u=g(j+1),w=g(j+2); o.push_back({u.a+3+(j==1)+h[j].a+h[j-1].a,u.b+h[j].b+h[j-1].b}); o.push_back({w.a+h[j].a-1,w.b+h[j].b}); }
     for(int i=j+3;i<n;i++) o.push_back(x.R[i]);
     x.R=o; eras++; n=o.size(); if(n>ml) ml=n; if(eras>le) le=eras;
     bool bad=o[0].a<0; for(int i=1;i<n;i++) if(o[i].a<1) bad=true;
     if(bad){ if(x.p>>25){printf("SMALL BLOCK D=%d\n",D);exit(1);} small++; if(x.p>smallmax)smallmax=x.p;
        if((x.R[0].b)==0) break; // a tiny member u=0: covered by the direct run; keep the class for u >= 1
        L q=(L)1<<x.K; for(auto&r:x.R) r.a+=r.b; x.p+=q; }
     if(n==2){ closed++; L d=o[0].a-2*o[1].a; if(o[0].b!=2*o[1].b) {puts("not two-block law");exit(1);} out.insert((int)d); break; } } }
  #pragma omp critical
  { printf("D=%d K=%d: closed %ld, single members run %ld, u=0 members left to the direct run %ld (largest %ld), most blocks %d, longest trip %ld eras; next D:",D,KM,closed,single,small,(long)smallmax,ml,le); for(int d:out) printf(" %d",d); printf("\n  open classes:"); for(auto&o:open) if(o.first%8==0) printf(" 2^%d:%ld",o.first,o.second); puts(""); } } }
