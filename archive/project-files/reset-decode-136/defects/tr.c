// tr TM snapfile nsteps : from snapshot ("t state pos tape-with-|"), print sweeps: at each local extreme print t pos state, and tape at left-turns if verbose
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<20)
unsigned char tape[N]; int W[6][2],M[6][2],S[6][2]; char buf[N];
int main(int argc,char**argv){const char*tm=argv[1];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[2]=='-'){W[s][b]=-1;continue;} W[s][b]=p[0]-'0';M[s][b]=p[1]=='R'?1:-1;S[s][b]=p[2]-'A';}
  FILE*f=fopen(argv[2],"r"); long long t; char stc; long long h; if(fscanf(f,"%lld %c %lld %s",&t,&stc,&h,buf)!=4) return 1; fclose(f);
  // buf has '|' before head cell; h is absolute head pos
  int n=strlen(buf), hi_=strchr(buf,'|')-buf; long long base=N/2 - (h - 0); // abs position p -> index base+p
  long long abslo=h-hi_; int k=0; for(int i=0;i<n;i++){ if(buf[i]=='|') continue; tape[base+abslo+k]=buf[i]-'0'; k++;}
  long long pos=base+h; int s=stc-'A'; long long ns=atoll(argv[3]); int verbose=argc>4?atoi(argv[4]):0; long long lo=base+abslo, hi=lo+k-1;
  int dir=0;
  for(long long i=0;i<ns;i++){int b=tape[pos]; if(W[s][b]<0){printf("HALT %lld\n",t+i);return 0;}
    int nd=M[s][b];
    if(dir!=0 && nd!=dir){ printf("%lld %c%d %lld%s", t+i, 'A'+s, b, pos-base, nd>0?" ":"\n");
      if(verbose && nd>0){ printf(" "); for(long long j=lo;j<=hi;j++){ if(j==pos) putchar('|'); putchar('0'+tape[j]);} printf("\n");}}
    dir=nd; tape[pos]=W[s][b];pos+=nd;s=S[s][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;}
  printf("END %lld %c %lld ",t+ns,'A'+s,pos-base); for(long long j=lo;j<=hi;j++){ if(j==pos) putchar('|'); putchar('0'+tape[j]);} printf("\n");
}
