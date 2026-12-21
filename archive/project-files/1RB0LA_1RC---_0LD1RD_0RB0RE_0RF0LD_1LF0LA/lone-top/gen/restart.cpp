#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int argc,char**argv){ ll N=atoll(argv[1]); const char* M="1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA";
 int W[6][2],D[6][2],Q[6][2]; for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*x=M+7*s+3*b; if(x[0]=='-'){Q[s][b]=-1;continue;} W[s][b]=x[0]-'0'; D[s][b]=x[1]=='R'?1:-1; Q[s][b]=x[2]-'A';}
 vector<char> T(1<<27,0); ll h=1<<26, lo=h, hi=h; int q=0; ll lastp=-1;
 for(ll i=0;i<N;i++){
  if(h<=lo && i-lastp>1000){ lastp=i; // head at (new) left end
    printf("%lld state=%c at left end, right RLE:",i,'A'+q); ll p=h; int cnt=0; while(p<=hi && cnt<60){ int v=T[p]; ll s=p; while(p<=hi&&T[p]==v)p++; printf(" %d^%lld",v,p-s); cnt++; } printf("\n"); }
  int b=T[h]; if(Q[q][b]<0){ printf("HALT %lld\n",i); return 0;} T[h]=W[q][b]; int nq=Q[q][b]; h+=D[q][b]; q=nq; if(h<lo)lo=h; if(h>hi)hi=h; }
}
