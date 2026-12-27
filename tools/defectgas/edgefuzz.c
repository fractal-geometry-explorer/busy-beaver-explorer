// edgefuzz: edge prefix (word) + random filler: blocks 1^k (k geometric-ish 1..KMAX) then 0^j (j=1, or 2..3 with prob P00 percent), length 20..LENMAX, then blank.
// Head starts on first blank in state A (as after a right turn) or on first filler cell in random state (mode 1). Counts edge halts and garbage halts.
// usage: edgefuzz M PREFIX TRIALS STEPS seed P00 KMAX LENMAX mode
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){ const char*m=argv[1]; const char*pre=argv[2]; int TR=atoi(argv[3]); long long ST=(long long)atof(argv[4]); srand(atoi(argv[5])); int P00=atoi(argv[6]),KMAX=atoi(argv[7]),LENMAX=atoi(argv[8]),mode=atoi(argv[9]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long NC=strlen(pre); long M=2000000; unsigned char*t=malloc(M); long eh=0,gh=0; int shown=0; long maxmoved=0;
  for(int tr=0;tr<TR;tr++){ long base=M/4; memset(t+base-2000,0,LENMAX+NC+6000); for(long i=0;i<NC;i++)t[base+i]=pre[i]-'0'; long x=base+NC; long len=20+rand()%LENMAX; long x0=x;
    while(x<base+NC+len){ int k=1; while(k<KMAX&&rand()%3==0)k++; if(rand()%100<P00/2&&x==x0)k=0; for(int i=0;i<k;i++)t[x++]=1; int j=1; if(rand()%100<P00)j=2+rand()%2; for(int i=0;i<j;i++)t[x++]=0; }
    long xe=x; static char fil[128]; { int i=0; for(long q=x0;q<xe&&i<100;q++)fil[i++]='0'+t[q]; fil[i]=0; } long pp= mode? x0: x; int s= mode? rand()%6: 0; int s00=s; long l2=base,h2=x; int halted=0; long long n;
    for(n=0;n<ST;n++){ int r=t[pp]; if(H[s][r]){halted=1;break;} int d=D[s][r]; t[pp]=W[s][r]; s=S[s][r]; pp+=d; if(pp<l2)l2=pp; if(pp>h2)h2=pp; if(pp<base-1900||pp>base+NC+LENMAX+3900)break; }
    if(base-l2>maxmoved)maxmoved=base-l2;
    if(halted){ if(pp<=l2+1){ eh++; if(shown++<6){printf("EDGE HALT trial %d after %lld steps, edge moved %ld, start state %c: first 100 filler cells ",tr,n,base-l2,'A'+s00); puts(fil);} } else gh++; }
    memset(t+l2-2,0,h2-l2+4);
  }
  printf("%d trials, %ld edge halts, %ld garbage halts, max edge move %ld\n",TR,eh,gh,maxmoved);
}
