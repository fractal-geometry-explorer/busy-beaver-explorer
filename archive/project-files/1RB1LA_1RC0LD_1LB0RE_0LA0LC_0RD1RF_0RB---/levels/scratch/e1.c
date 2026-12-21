#include <stdio.h>
#include <stdlib.h>
static const char *M="1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---";
int W[6][2],Dd[6][2],N[6][2];
int main(int argc,char**argv){
  long long maxs=atoll(argv[1]);
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=M+7*q+3*b; W[q][b]=x[0]-'0'; Dd[q][b]=x[1]=='R'?1:-1; N[q][b]=x[2]=='-'?-1:x[2]-'A';}
  long SZ=1L<<24; unsigned char*t=calloc(SZ,1); long p=SZ/2; int q=0; long cnt=0;
  for(long long s=0;s<maxs;s++){
    int b=t[p]; int nq=N[q][b]; if(nq<0){printf("HALT %lld\n",s);return 0;}
    if(q==4&&b==1){ cnt++; if(cnt<=200000){ printf("%lld ",s); for(long i=p-12;i<p+14;i++) putchar(i==p?'[':'0'+t[i]); putchar('\n');} }
    t[p]=W[q][b]; p+=Dd[q][b]; q=nq;
  }
  fprintf(stderr,"E1 count %ld\n",cnt);
}
