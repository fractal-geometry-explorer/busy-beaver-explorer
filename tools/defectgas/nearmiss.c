// whenever the machine is in state Q, tally the actual cells at the given offsets (halting chain pattern)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){
  char*m=argv[1]; long long N=atoll(argv[2]); int Q=argv[3][0]-'A'; int no=argc-4; int off[8],req[8];
  for(int i=0;i<no;i++){ sscanf(argv[4+i],"%d:%d",&off[i],&req[i]); }
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1<<27; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0;
  long long cnt[256]={0}, first[256]={0}, last[256]={0}; long lastpos[256];
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);break;}
    if(st==Q){ int k=0; for(int i=0;i<no;i++) k|=tp[p+off[i]]<<i; if(!cnt[k])first[k]=n; cnt[k]++; last[k]=n; lastpos[k]=(p-lo<hi-p)?-(p-lo):(hi-p); }
    tp[p]=W[st][r]; p+=D[st][r]; st=S[st][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
  for(int k=0;k<(1<<no);k++) if(cnt[k]){ int miss=0; for(int i=0;i<no;i++) if(((k>>i)&1)!=req[i]) miss++;
    printf("miss %d  cells",miss); for(int i=0;i<no;i++) printf(" %+d=%d",off[i],(k>>i)&1); printf("  count %lld first %lld last %lld (end dist %ld)\n",cnt[k],first[k],last[k],lastpos[k]); }
}
