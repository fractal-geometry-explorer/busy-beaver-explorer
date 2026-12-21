// collect non-pass events: maximal runs of steps that are not part of the two sweeping passes
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<23)
unsigned char t[SZ], b4[SZ];
int main(int argc,char**argv){
  long long n=atoll(argv[1]); long p=SZ/2,lo=p,hi=p; int s=0; int inev=0; long emin=0,emax=0; int es=0; long ep=0; long long est=0;
  char before[400],after[400]; long bl=0;
  int prevnormal=0;
  for(long long i=0;i<n;i++){
    int r=t[p];
    int normal=0;
    if(s==0&&r==0&&t[p+1]==1) normal=1;          // A on 0, 1 ahead
    else if(s==1&&r==1&&prevnormal==1) normal=1;  // B after normal A
    else if(s==4&&r==1&&t[p-1]==0) normal=2;      // E on 1, 0 behind
    else if(s==2&&r==0&&prevnormal==2) normal=2;  // C after normal E
    if(!normal && !inev){ inev=1; emin=emax=p; es=s; ep=p; est=i; memcpy(b4+p-200,t+p-200,400); }
    if(inev && normal){
      // event ended: print state at start, window, end state
      long a=emin-1,b=emax+1;
      printf("%c%c ",'A'+es, (ep>=a&&ep<=b)?'0'+(int)(ep-a):'?');
      for(long j=a;j<=b;j++) putchar('0'+b4[j]);
      printf(" -> %c%ld ",'A'+s,p-a); for(long j=a;j<=b;j++) putchar('0'+t[j]); printf(" %lld\n",i-est);
      inev=0;
    }
    if(inev){ if(p<emin)emin=p; if(p>emax)emax=p; }
    if(N[s][r]<0){printf("HALT %lld\n",i);return 0;}
    prevnormal=normal;
    t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
    if(inev){ if(p<emin)emin=p; if(p>emax)emax=p; if(emax-emin>150){ printf("LONG event at %lld\n",i); inev=0; } }
  }
}
