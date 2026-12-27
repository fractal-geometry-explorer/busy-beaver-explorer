// The longest alternating stretch 1010... of the tape at powers of two, and the share of steps the head spends in it.
//   g++ -O2 -o stretch stretch.cpp && ./stretch 2e10      # about 4 minutes
#include <bits/stdc++.h>
using namespace std;typedef long long ll;
static unsigned char T[1<<25];
int main(int c,char**v){if(c<2)return 2;const char*P="1RB0LB1RC1LE1LD0RF---1LB0LA0LC1LB1RA";ll N=atof(v[1]);
ll h=1<<24,o=h,lo=h,hi=h;int s=0;ll nxt=1000000,in=0,tot=0,trip=0;
// long alternating stretch: recomputed at every new right cell
ll a=h,b=h;
for(ll t=0;t<N;t++){const char*q=P+6*s+3*T[h];T[h]=*q-48;h+=q[1]=='R'?1:-1;s=q[2]-65;lo=min(lo,h);
 if(h>hi){hi=h;trip++;if(trip%30==0){ll i=hi-80,best=0,bi=0,st=i;while(i>lo){if(T[i]!=T[i-1])i--;else{if(st-i>best)best=st-i,bi=i;i--;st=i;}}a=bi;b=bi+best;}}
 in+=(h>a&&h<b);tot++;
 if(t==nxt){printf("%.3g steps: tape %lld..%lld, longest alternating stretch %lld..%lld (%lld), share of steps in it %.4f, right visits %lld\n",(double)t,lo-o,hi-o,a-o,b-o,b-a,(double)in/tot,trip/3);in=tot=0;nxt*=2;fflush(stdout);}}
}
