// naive TM sim; dump tape whenever head at leftmost visited cell (new or equal min) every k-th time
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  char*tm=argv[1]; long long N=atoll(argv[2]); int mode=atoi(argv[3]); // mode 0: dump at left-end visits; 1: right-end
  int W[6][2],D[6][2],Q[6][2];
  for(int i=0;i<6;i++)for(int s=0;s<2;s++){char*t=tm+7*i+3*s; if(t[2]=='-'){Q[i][s]=-1;continue;} W[i][s]=t[0]-'0';D[i][s]=t[1]=='R'?1:-1;Q[i][s]=t[2]-'A';}
  int SZ=1<<24; unsigned char*tape=calloc(SZ,1); long p=SZ/2,lo=p,hi=p; int q=0;
  long long visits=0;
  for(long long n=0;n<N;n++){
    int s=tape[p]; if(Q[q][s]<0){printf("HALT %lld\n",n);return 0;}
    tape[p]=W[q][s]; p+=D[q][s]; q=Q[q][s];
    if(p<lo)lo=p; if(p>hi)hi=p;
    if((mode==0&&p==lo)||(mode==1&&p==hi)){ visits++;
      if(argc>4 && visits%atoi(argv[4])) continue;
      printf("%lld %c %ld: ",n+1,'A'+q,hi-lo+1);
      // RLE print
      long i=lo; while(i<=hi){int c=tape[i]; long j=i; while(j<=hi&&tape[j]==c)j++; if(j-i>1)printf("%d^%ld ",c,j-i); else printf("%d ",c); i=j;}
      printf("\n");}
    if(p<2||p>SZ-2){printf("OOB\n");return 0;}
  }
}
