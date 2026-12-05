// rwin: print the k-windows seen strictly right of the head (offsets >= 1): every step for the NEAR nearest
// offsets, and the whole right side every P steps.  usage: rwin MACHINE T k P NEAR > windows.txt
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<25)
unsigned char tape[N];
int main(int argc,char**argv){
  const char*m=argv[1]; long long T=atoll(argv[2]); int k=atoi(argv[3]); long long P=atoll(argv[4]); int near=atoi(argv[5]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3;
    if(p[0]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; nx[s][r]=p[2]-'A';}
  char *seen=calloc(1<<k,1); long pos=N/2,hi=pos; int st=0;
  for(long long t=0;t<T;t++){
    // near windows every step
    for(int o=1;o<=near;o++){ int w=0; for(int j=0;j<k;j++) w=(w<<1)|tape[pos+o+j]; seen[w]=1; }
    if(t%P==0){ for(long o=pos+1;o<=hi+k;o++){ int w=0; for(int j=0;j<k;j++) w=(w<<1)|tape[o+j]; seen[w]=1; } }
    int r=tape[pos]; if(nx[st][r]<0){printf("HALT\n");return 0;}
    tape[pos]=wr[st][r]; pos+=mv[st][r]; st=nx[st][r]; if(pos>hi)hi=pos;
  }
  int n=0; for(int w=0;w<(1<<k);w++) if(seen[w]){ n++; for(int j=k-1;j>=0;j--) putchar('0'+((w>>j)&1)); putchar('\n'); }
  fprintf(stderr,"%d of %d windows seen\n",n,1<<k);
}
