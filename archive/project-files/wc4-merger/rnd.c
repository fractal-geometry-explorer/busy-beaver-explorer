// random digit tapes for 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---; direct simulation; report halts
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// states A..F = 0..5 ; tr[state][sym] = write, dir(+1 R,-1 L), next (-1 halt)
int W[6][2]={{1,1},{0,0},{1,1},{1,1},{1,0},{0,0}};
int Dm[6][2]={{1,-1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,0},{2,4},{3,1},{4,5},{2,0},{2,-1}};
#define TL (1<<22)
unsigned char tape[TL];
const char* WALLS[]={"1000","110","10000","1010","10","100000","1000000","11000","1110"};
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){
  int trials=atoi(argv[1]); long long maxsteps=atoll(argv[2]); int maxrun=atoi(argv[3]); int nwalls=atoi(argv[4]);
  int nwalltypes=atoi(argv[5]); rs+=atoi(argv[6]);
  int halts=0;
  for(int t=0;t<trials;t++){
    memset(tape,0,TL); int p=TL/2; char desc[4096]; int dl=0;
    int nd=1+xr()%nwalls;
    int lefts = xr()%2; // start with S at left end
    if(lefts){ tape[p++]=1; tape[p++]=0; dl+=sprintf(desc+dl,"[0]S ");}
    for(int i=0;i<nd;i++){
      int minrun=atoi(argv[7]); int r = minrun + xr()%maxrun;
      int w=xr()%nwalltypes;
      for(int k=0;k<r;k++){tape[p++]=1;tape[p++]=0;tape[p++]=0;}
      for(const char*c=WALLS[w];*c;c++) tape[p++]=*c-'0';
      if(dl<3900) dl+=sprintf(desc+dl,"[%d]w%d ",r,w);
    }
    int last=xr()%maxrun; for(int k=0;k<last;k++){tape[p++]=1;tape[p++]=0;tape[p++]=0;}
    tape[p++]=1;tape[p++]=0;tape[p++]=1; dl+=sprintf(desc+dl,"[%d]",last);
    int st=2; long long s; int halted=0;
    for(s=0;s<maxsteps;s++){
      int sym=tape[p]; int nx=N[st][sym]; if(nx<0){halted=1;break;}
      tape[p]=W[st][sym]; p+=Dm[st][sym]; st=nx;
      if(p<2||p>TL-2){break;}
    }
    if(halted){halts++; printf("HALT steps=%lld %s\n",s,desc);}
  }
  printf("trials=%d halts=%d\n",trials,halts);
}
