// Travelling patterns at the far end.  See README, "The front of the tape".
// Is there a tape T, endless to the left and regular (I O O O I O O O ...) from position 0 on, that one round turns into T moved right by v words?
//   ./travel V 0 0     the exact debt (visits used up, -6..57)
//   ./travel V 1 CAP   the debt after every L may be any even number 2..CAP (plus 1 in state 1)
// Exhaustive: a node is (last v letters, state x / 1 / 1 I / dead, debt); nodes without an endless past are removed, the rest are run into the far end.
// build: g++ -O2 -std=c++17 -o travel c/travel.cpp
#include <bits/stdc++.h>
using namespace std;typedef long long I;
static int dg(int v,I&d){I n=v-d;int r=n&1;d=-((n-r)/2);return r;}
int v;const int DL=-6,DH=57,ND=DH-DL+1;static bool R;static int CAP;
struct S{int m;I d;}; // one input letter -> output letters; list of (out,state)
static void stp(S s,int u,vector<pair<int,S>>&o){o.clear();int m=s.m;I d=s.d;int w;bool fr=false;
 for(;;){ if(m==3){if(u==2){d*=2;w=2;}else w=dg(u,d);break;}
  if(m==2){if(u==0){w=2;d=2*d-2;m=3;}else if(u==1){w=dg(1,d);d-=1;m=1;}else{w=dg(1,d);d-=2;m=0;}break;}
  if(u==0){d+=1;w=dg(0,d);break;} if(m==0&&u==1){w=2;d=2*d+1;m=1;fr=true;break;} if(m==0){w=2;d*=2;fr=true;break;}
  if(u==2){d+=1;u=0;m=0;continue;} d+=1;w=dg(0,d);m=2;break;}
 if(fr&&R){for(int e=2;e<=CAP;e+=2)o.push_back({w,{m,e+(m==1)}});} else o.push_back({w,{m,d}});}
int main(int c,char**a){v=atoi(a[1]);R=atoi(a[2]);CAP=atoi(a[3]);long P=1;for(int i=0;i<v;i++)P*=3;long N=P*4*ND;auto id=[&](long h,S s){return (h*4+s.m)*ND+(s.d-DL);};
 // h: letters t_{j-v} .. t_{j-1}, lowest digit = t_{j-v}
 vector<int> in(N,0);vector<pair<int,S>> o;auto each=[&](long q,auto f){I d=q%ND+DL;long r=q/ND;int m=r%4;long h=r/4;int need=h%3;for(int t=0;t<3;t++){stp({m,d},t,o);for(auto&x:o)if(x.first==need&&x.second.d>=DL&&x.second.d<=DH)f(t,id(h/3+t*(P/3),x.second));}};
 for(long q=0;q<N;q++)each(q,[&](int,long u){in[u]++;});
 vector<char> dead(N,0);vector<long> st;for(long q=0;q<N;q++)if(!in[q]){dead[q]=1;st.push_back(q);}while(!st.empty()){long q=st.back();st.pop_back();each(q,[&](int,long u){if(!--in[u]&&!dead[u]){dead[u]=1;st.push_back(u);}});}
 long alive=0,al3=0;for(long q=0;q<N;q++)if(!dead[q]){alive++;if((q/ND)%4<3)al3++;}
 printf("v=%d %s: nodes with an infinite past %ld, defect alive in %ld\n",v,R?"relaxed":"exact",alive,al3);
 long sol=0;for(long q=0;q<N;q++){if(dead[q]||(q/ND)%4==3)continue;for(int ph=0;ph<4;ph++){set<long> cur{q};bool ok=false;for(int j=0;j<60&&!cur.empty();j++){set<long>nx;for(long z:cur)each(z,[&](int t,long u){if(t==(((j-ph)&3)==0))nx.insert(u);});cur=nx;for(long z:cur)if((z/ND)%4==3&&z%ND+DL==0&&j>v+4){ok=true;}if(ok)break;}
   if(ok){if(sol++<5){long h=q/ND/4;printf(" front: ...");for(int i=0;i<v;i++){putchar("OIL"[h%3]);h/=3;}printf(" | far end phase %d, state %ld debt %ld\n",ph,(q/ND)%4,q%ND+DL);}}}}
 printf(" solutions at the front: %ld\n",sol);}
