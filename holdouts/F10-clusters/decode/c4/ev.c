// generic: print RLE tape each time head is at new-or-current left edge in given state. args: machine state maxsteps maxevents
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int c,char**v){const char*m=v[1];int ST=v[2][0]-'A';double maxs=atof(v[3]);long maxe=atol(v[4]);
 int right=c>5&&v[5][0]=='R';
 int W[6][2],Mv[6][2],S[6][2];
 for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
  if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
 long p=N/2,lo=p,hi=p;int q=0;unsigned long long t=0;long ne=0;
 while(t<maxs&&ne<maxe){int b=tape[p];int nq=S[q][b];if(nq<0){printf("HALT %llu\n",t);return 0;}
  tape[p]=W[q][b];p+=Mv[q][b];q=nq;t++;if(p<lo)lo=p;if(p>hi)hi=p;
  if(q==ST&&(right?p==hi:p==lo)){ne++;printf("%llu %ld:",t,p-N/2);
   long i=lo;while(i<=hi){long j=i;while(j<=hi&&tape[j]==tape[i])j++;printf(" %d^%ld",tape[i],j-i);i=j;}printf("\n");}
 }return 0;}
