#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// simfrom TM state tape N : start with head at cell 0 of tape (leftmost), print tape at each new left record
int W[6][2],D[6][2],S[6][2];
int main(int c,char**v){char*t=v[1];int s=v[2][0]-'A';char*init=v[3];long N=atol(v[4]);
 for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*x=t+7*i+3*r; if(x[0]=='-'){S[i][r]=-1;continue;} W[i][r]=x[0]-'0';D[i][r]=x[1]=='R'?1:-1;S[i][r]=x[2]-'A';}
 long L=1<<24; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p+strlen(init)-1; for(long i=0;init[i];i++)tp[p+i]=init[i]-'0';
 for(long st=0;st<N;st++){int r=tp[p]; if(S[s][r]<0){printf("HALT %ld\n",st);return 0;}
  tp[p]=W[s][r]; p+=D[s][r]; s=S[s][r]; if(p>hi)hi=p;
  if(p<lo){lo=p; printf("%ld %c ",st,'A'+s); for(long i=lo;i<=hi;i++)putchar('0'+tp[i]); putchar('\n');}
 }}
