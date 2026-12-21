#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// count trips (returns to leftmost visited cell) and print at each record: trip index, state
int W[6][2],D[6][2],S[6][2];
int main(int c,char**v){char*t=v[1];int s=v[2][0]-'A';char*init=v[3];long N=atol(v[4]);
 for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*x=t+7*i+3*r; if(x[0]=='-'){S[i][r]=-1;continue;} W[i][r]=x[0]-'0';D[i][r]=x[1]=='R'?1:-1;S[i][r]=x[2]-'A';}
 long L=1<<24; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p+strlen(init)-1; for(long i=0;init[i];i++)tp[p+i]=init[i]-'0';
 long trips=0; int away=0;
 for(long st=0;st<N;st++){int r=tp[p]; if(S[s][r]<0){printf("HALT %ld\n",st);return 0;}
  tp[p]=W[s][r]; p+=D[s][r]; s=S[s][r]; if(p>hi)hi=p;
  if(p>lo) away=1;
  if(p<=lo && away){ trips++; away=0; int rec=p<lo; if(p<lo)lo=p; printf("trip %ld step %ld %c %s ",trips,st,'A'+s,rec?"REC":"ret"); for(long i=lo;i<lo+40;i++)putchar('0'+tp[i]); putchar('\n');}
 }}
