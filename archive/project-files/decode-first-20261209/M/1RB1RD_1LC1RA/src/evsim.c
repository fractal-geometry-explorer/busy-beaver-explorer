/* evsim N0 NV CF: true run until visit CF, then block cut to N0+(n-N0)%4 words at every visit (small-block model).
   Counts: events (sweeps in which the head extends the tape to the left), E-reads-0 patterns (cells p-1,p-2,p-3),
   whether the pattern occurs at the far end (p-3 < lo at that moment or p-2<=lo). Prints first far-end cells after each event. */
#include <stdio.h>
#include <stdlib.h>
#define CAP (1L<<26)
static const char*M="1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB";
int W[6][2],D[6][2],S[6][2];
int main(int argc,char**argv){
 int N0=atoi(argv[1]); long NV=atol(argv[2]); long CF=atol(argv[3]); int PE=argc>4?atoi(argv[4]):0;
 for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=M+7*i+3*b; if(t[0]=='-')S[i][b]=-1; else {W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]-'A';}}
 unsigned char*tp=calloc(CAP,1); long head=CAP/2,lo=head,hi=head; int st=0; long vis=0; unsigned long long k=0;
 long pat[2][8]={{0}}; long events=0; int evflag=0; long lastev=0;
 const char*WD="10111010";
 for(;;){int y=tp[head];int ns=S[st][y];
  if(ns<0){printf("HALT vis %ld step %llu events %ld\n",vis,k,events);break;}
  if(st==4&&y==0){ int far=(head-3<lo); pat[far][tp[head-1]*4+tp[head-2]*2+tp[head-3]]++; }
  tp[head]=W[st][y]; head+=D[st][y]; st=ns; k++;
  if(head<lo){lo=head; evflag=1;}
  if(head<2){printf("overflow\n");return 1;}
  if(head>hi){hi=head; if(st==1){ vis++;
    if(evflag){ events++; if(PE){ printf("ev %ld vis %ld gap %ld far: ",events,vis,vis-lastev); for(long p=lo;p<lo+PE;p++)putchar('0'+tp[p]); putchar('\n');} lastev=vis; evflag=0;}
    long q=head-1; long n=0; for(;;){int ok=1; for(int j=0;j<8;j++) if(tp[q-j]!=WD[j]-'0'){ok=0;break;} if(!ok)break; q-=8;n++;}
    if(N0 && vis>=CF && n>N0){ long n2=N0+((n-N0)%4); long d=(n-n2)*8;
        for(long p=q+1;p+d<=head;p++) tp[p]=tp[p+d]; for(long p=head-d+1;p<=head;p++)tp[p]=0; head-=d; hi=head; }
    if(vis>=NV)break; } }
 }
 printf("visits %ld steps %llu events %ld lo-span %ld\n",vis,k,events,hi-lo);
 for(int f=0;f<2;f++){printf(f?"far: ":"interior: "); for(int j=0;j<8;j++)printf("%d%d%d:%ld ",j>>2,(j>>1)&1,j&1,pat[f][j]); printf("\n");}
}
