#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  char*tm=argv[1]; long long N=atoll(argv[2]);
  int W[6][2],D[6][2],Q[6][2];
  for(int i=0;i<6;i++)for(int s=0;s<2;s++){char*t=tm+7*i+3*s; if(t[2]=='-'){Q[i][s]=-1;continue;} W[i][s]=t[0]-'0';D[i][s]=t[1]=='R'?1:-1;Q[i][s]=t[2]-'A';}
  long SZ=1L<<27; unsigned char*tape=calloc(SZ,1); long p=SZ/2,lo=p,hi=p; int q=0;
  for(long long n=0;n<N;n++){int s=tape[p]; if(Q[q][s]<0){printf("HALT %lld\n",n);return 0;} tape[p]=W[q][s]; p+=D[q][s]; q=Q[q][s]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<1||p>SZ-2){printf("OOB\n");return 1;}}
  while(lo<hi && tape[lo]==0 && lo<p) lo++;
  while(hi>lo && tape[hi]==0 && hi>p) hi--;
  printf("%d %ld\n",q,p-lo);
  for(long i=lo;i<=hi;i++) putchar('0'+tape[i]); putchar('\n');
}
