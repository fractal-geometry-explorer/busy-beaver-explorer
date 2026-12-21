#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],Mv[6][2],N[6][2];
const char*M="1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF";
#define SZ (1<<24)
unsigned char t[SZ];
int main(int argc,char**argv){
  int trials=atoi(argv[1]); long steps=atol(argv[2]); int nl=atoi(argv[3]), nr=atoi(argv[4]); double pT=atof(argv[5]), pE=atof(argv[6]); srand(atoi(argv[7])); int st=atoi(argv[8]);
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=M+7*q+3*b; if(p[0]=='-'){N[q][b]=-1;continue;} W[q][b]=p[0]-'0'; Mv[q][b]=p[1]=='R'?1:-1; N[q][b]=p[2]-'A';}
  int halts=0,esc=0;
  for(int tr=0;tr<trials;tr++){
    memset(t,0,SZ); long h=SZ/2;
    long p=h-1; for(int i=0;i<nl;i++){ if(rand()&1) t[p--]=1; else {t[p--]=1; t[p--]=0;} }   // tape order {1,01} read leftward: 1 or (0 1)
    p=h; if(st==1){t[p++]=1;} else if(st==0){t[p++]=0;t[p++]=1;t[p++]=0;t[p++]=0;}
    for(int i=0;i<nr;i++){ double u=rand()/(double)RAND_MAX; int n=rand()%8; if(rand()%3==0) n=0;
      if(u<pT){t[p++]=1;t[p++]=0;} else if(u<pT+pE){ for(int j=0;j<2*n+2;j++) t[p++]=1; p+=2;} else { for(int j=0;j<2*n+1;j++) t[p++]=1; p+=2;} }
    int q=st; long s;
    for(s=0;s<steps;s++){
      int b=t[h]; if(N[q][b]<0){halts++; if(halts<6) printf("halt trial %d step %ld\n",tr,s); break;}
      t[h]=W[q][b]; h+=Mv[q][b]; q=N[q][b]; if(h<1||h>=SZ-1){esc++;break;}
    }
  }
  printf("trials %d halts %d escaped %d\n",trials,halts,esc);
}
