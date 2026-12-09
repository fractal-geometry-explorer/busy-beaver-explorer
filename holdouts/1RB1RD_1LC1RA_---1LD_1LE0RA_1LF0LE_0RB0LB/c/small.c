/* small NPAIRS RUNS N0 MAXEV MAXVIS SEED [PB]: random region of NPAIRS pairs (x,1), x=1 with prob PB (default .5),
   then (01011101)^N0, head in B on the blank right of it. Block cut to N0+(n-N0)%4 words at every visit.
   An event is a sweep in which the head extends the tape at the far (left) end.  Per run: the number of events
   before a halt (or the run is censored at MAXEV events or MAXVIS visits).  Environment: PERRUN=1 prints each run,
   SHOW=1 the far end at each halt, SHOWEV=1 the far end after each event.  The random-region model of README. */
#include <stdio.h>
#include <stdlib.h>
#define CAP (1L<<22)
static const char*M="1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB";
int W[6][2],D[6][2],S[6][2];
static unsigned long long rs=88172645463325252ULL; static unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){
 int NP=atoi(argv[1]),RUNS=atoi(argv[2]),N0=atoi(argv[3]),MAXEV=atoi(argv[4]); long MAXV=atol(argv[5]); rs+=atol(argv[6]); double PB=argc>7?atof(argv[7]):.5;
 for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=M+7*i+3*b; if(t[0]=='-')S[i][b]=-1; else {W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]-'A';}}
 unsigned char*tp=malloc(CAP); long hist[1000]={0}; long cens=0, halts=0, totev=0, firstpair[2][2]={{0}};
 const char*WD="10111010";
 for(int r=0;r<RUNS;r++){
  for(long i=0;i<CAP;i++)tp[i]=0;
  long p=CAP/2; long lo=p; for(int i=0;i<NP;i++){ tp[p++]= (xr()%1000000)<PB*1e6; tp[p++]=1; }
  for(int w=0;w<N0;w++) for(int j=7;j>=0;j--) tp[p++]=WD[j]-'0';
  long head=p,hi=p; int st=1; long vis=0,ev=0; int evf=0; int halted=0;
  for(;;){ int y=tp[head]; int ns=S[st][y];
   if(ns<0){ halted=1; if(getenv("SHOW")){printf("halt ev %ld vis %ld head-lo %ld: ",ev,vis,head-lo); for(long u=lo-2;u<lo+40;u++)putchar(u==head?'H':'0'+tp[u]); putchar(10);} break; }
   tp[head]=W[st][y]; head+=D[st][y]; st=ns;
   if(head<lo){lo=head;evf=1;}
   if(head<2||head>CAP-2){printf("overflow\n");return 1;}
   if(head>hi){hi=head; if(st==1){ vis++;
     if(evf){ev++;evf=0; if(getenv("SHOWEV")){printf("  ev %ld vis %ld far: ",ev,vis); for(long u=lo;u<lo+40;u++)putchar('0'+tp[u]); putchar(10);} }
     long q=head-1; long n=0; for(;;){int ok=1; for(int j=0;j<8;j++) if(tp[q-j]!=WD[j]-'0'){ok=0;break;} if(!ok)break; q-=8;n++;}
     if(n>N0){ long n2=N0+((n-N0)%4); long d=(n-n2)*8;
        for(long u=q+1;u+d<=head;u++) tp[u]=tp[u+d]; for(long u=head-d+1;u<=head;u++)tp[u]=0; head-=d; hi=head; }
     if(ev>=MAXEV||vis>=MAXV)break; } }
  }
  totev+=ev; if(getenv("PERRUN"))printf("run %d ev %ld halted %d vis %ld\n",r,ev,halted,vis);
  if(halted){ halts++; hist[ev<999?ev:999]++; } else cens++;
 }
 printf("NP %d N0 %d runs %d halts %ld censored %ld total events %ld\n",NP,N0,RUNS,halts,cens,totev);
 for(int i=0;i<1000;i++) if(hist[i]) printf("  halt during event %d: %ld\n",i,hist[i]);
}
