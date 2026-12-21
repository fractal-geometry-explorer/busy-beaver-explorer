// usage: simruns MACHINE STEPS MODE EVERY START
// prints at events: step state headpos-rel and tape as runs: "a.b" pairs (len of 1-run . len of following 0-run), head marked
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char tp[N];
int main(int argc,char**argv){
  const char*m=argv[1]; double S=atof(argv[2]); char mode=argv[3][0];
  long every=atol(argv[4]); double start=atof(argv[5]);
  int W[6][2],D[6][2],NS[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*c=m+s*7+r*3;
    if(c[0]=='-'){NS[s][r]=-1;W[s][r]=0;D[s][r]=0;}else{W[s][r]=c[0]-'0';D[s][r]=c[1]=='R'?1:-1;NS[s][r]=c[2]-'A';}}
  long p=N/2,lo=p,hi=p; int s=0; long cnt=0; long long t, T=(long long)S;
  for(t=0;t<T;t++){
    int r=tp[p]; int ns=NS[s][r];
    if(ns<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=W[s][r]; p+=D[s][r]; s=ns;
    int ev=0;
    if(p<lo){lo=p; if(mode=='L'||mode=='l')ev=1;}
    else if(p>hi){hi=p; if(mode=='R'||mode=='r')ev=1;}
    else if(mode=='l'&&p==lo)ev=1; else if(mode=='r'&&p==hi)ev=1;
    if(ev && t+1>=start && cnt++%every==0){
      printf("%lld %c %ld |",t+1,'A'+s,p-lo);
      long i=lo; 
      while(i<=hi){ long a=0,b=0; while(i<=hi&&tp[i]==1){a++;i++;} while(i<=hi&&tp[i]==0){b++;i++;} printf(" %ld.%ld",a,b);} 
      putchar('\n');}
    if(p<2||p>N-3){printf("OUT\n");return 1;}
  }
  return 0;}
