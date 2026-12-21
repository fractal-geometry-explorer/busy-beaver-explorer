#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "pat.h"
static const char *TM="1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD";
static unsigned char*t; 
static int match(long long p,const char*s){for(;*s;s++,p++) if(t[p]!=*s-'0')return 0;return 1;}
int main(int c,char**v){long long N=atoll(v[1]);long long size=1LL<<27;t=calloc(size,1);long long h=size/2,lo=h,hi=h;int s=0;
 int lz=strlen(Z),lt=strlen(T),ltl=strlen(TL);
 for(long long i=0;i<N;i++){const char*p=TM+7*s+3*t[h]; if(p[0]=='-'){printf("HALT %lld\n",i);return 1;}
  t[h]=p[0]-'0'; h+=(p[1]=='R')?1:-1; s=p[2]-'A'; if(h>hi)hi=h;
  { if(h<lo)lo=h; if(s==2&&!t[h]&&match(h,Z)){ int allz=1; for(long long r=lo-1;r<h;r++) if(t[r]){allz=0;break;} if(!allz)continue;long long q=h+lz,n=0,m=0; while(match(q,W)){q+=20;n++;} if(!match(q,T))continue; q+=lt; while(match(q,U)){q+=10;m++;}
     if(!match(q,TL)){q-=10;m--; if(m<0||!match(q,TL))continue;} q+=ltl; int ok=1; for(long long r=q;r<=hi+1;r++) if(t[r]){ok=0;break;}
     if(ok)printf("step %lld: Z 8^%lld T (0 1)^%lld tail\n",i+1,n,m);}}}
 printf("no halt in %lld steps\n",N); return 0;}
