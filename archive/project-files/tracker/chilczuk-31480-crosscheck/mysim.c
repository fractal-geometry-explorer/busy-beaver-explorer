#include <stdio.h>
#include <stdlib.h>
/* own plain simulator for 1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD */
static const char *TM="1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD";
int main(int c,char**v){long long N=atoll(v[1]);long long size=1LL<<27;unsigned char*t=calloc(size,1);long long h=size/2,lo=h,hi=h;int s=0;
 for(long long i=0;i<N;i++){const char*p=TM+7*s+3*t[h]; if(p[0]=='-'){printf("HALT %lld\n",i);return 1;}
  t[h]=p[0]-'0'; h+=(p[1]=='R')?1:-1; s=p[2]-'A'; if(h<lo)lo=h; if(h>hi)hi=h;}
 long long a=lo,b=hi; while(a<h&&!t[a])a++; while(b>h&&!t[b])b--;
 printf("%lld %d %lld\n",N,s,h-a); for(long long i=a;i<=b;i++)putchar('0'+t[i]); putchar('\n'); return 0;}
