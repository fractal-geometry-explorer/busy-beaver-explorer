// search the run for state Q with left (tape order, ending next to head) == L and right (from head) starting with R, left beyond L all blank if blankL
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char t[N];
int main(int argc,char**argv){
  const char*m=argv[1]; long long T=atoll(argv[2]); int Q=argv[3][0]-'A'; const char*L=argv[4],*R=argv[5]; int blankL=atoi(argv[6]);
  int W[6][2],Mv[6][2],Nx[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=m+7*q+3*b; if(p[2]=='-'){Nx[q][b]=-1;continue;} W[q][b]=p[0]-'0';Mv[q][b]=p[1]=='R'?1:-1;Nx[q][b]=p[2]-'A';}
  long long h=N/2,lo=h; int q=0; int nl=strlen(L),nr=strlen(R);
  for(long long s=1;s<=T;s++){
    int b=t[h]; if(Nx[q][b]<0){printf("HALT\n");return 0;}
    t[h]=W[q][b]; h+=Mv[q][b]; q=Nx[q][b]; if(h<lo)lo=h;
    if(q!=Q) continue;
    int ok=1; for(int i=0;i<nl&&ok;i++) if(t[h-nl+i]!=L[i]-'0') ok=0;
    for(int i=0;i<nr&&ok;i++) if(t[h+i]!=R[i]-'0') ok=0;
    if(ok&&blankL){ for(long long i=lo;i<h-nl;i++) if(t[i]){ok=0;break;} }
    if(ok){printf("found at step %lld\n",s);return 0;}
  }
  printf("not found\n");
}
