// gcc -O2 -o episodes episodes.c && ./episodes 17200000000
// episodes MAX : a new-leftmost visit is 'steady' if among the first 12 pieces of the tape there is a run of >=3 equal standard tokens t_k (k>=5);
// an episode is a maximal run of non-steady visits. Prints counts per power-of-2 time.
#include <stdio.h>
#include <stdlib.h>
int W[6][2],Mv[6][2],Nx[6][2];
int main(int argc,char**v){char*m="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=m+i*7+b*3;if(p[2]=='-'){Nx[i][b]=-1;}else{W[i][b]=p[0]-'0';Mv[i][b]=p[1]=='R'?1:-1;Nx[i][b]=p[2]-'A';}}
 long long max=atoll(v[1]); int SZ=1<<26; unsigned char*t=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; int s=0;
 long long visits=0,irr=0,ep=0,nextp=1024; int prevst=1;
 for(long long k=1;k<=max;k++){int b=t[h]; if(Nx[s][b]<0){printf("HALT %lld\n",k);return 0;} t[h]=W[s][b]; h+=Mv[s][b]; s=Nx[s][b];
  if(h>hi)hi=h;
  if(h<lo){lo=h; visits++;
    long i=lo; int np=0; long prev=-1; int run=0, steady=0;
    while(i<=hi && np<12){ long j=i; while(j<hi && !(t[j]==0&&t[j+1]==0)) j++;
       long L=j-i+1; int ok=1; for(long q=i;q<=j;q++) if(t[q]!=((q-i)%2==1)) ok=0;
       long tok= (ok&&L%2==1)? (L-1)/2 : -1;
       if(tok>=5 && tok==prev) run++; else run=1; prev=tok; if(run>=3) steady=1;
       np++; i=j+1; }
    if(!steady){irr++; if(prevst) ep++;}
    prevst=steady;
  }
  if(k==nextp){ printf("%lld visits %lld irregular %lld episodes %lld\n",k,visits,irr,ep); fflush(stdout); nextp*=2;}
 }}
