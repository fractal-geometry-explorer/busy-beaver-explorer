/* vsim T0 NV N0 DUMP [CF]
 * 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB from blank tape.  A visit: the head extends the tape to the right in
 * state B; the tape read leftwards from the head is then 0 (10111010)^n R.  From visit CF on, the block is cut to
 * N0 + (n-N0) mod 4 words at every visit (N0 = 0: never).  For each visit >= T0 prints: visit, closest approach of
 * the head to the far end during the sweep (cells from the leftmost visited cell), length of R from the far end,
 * n, step count; with DUMP > 0, every DUMP-th visit also a line "TAPE <cells from the far end to the end of R>". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CAP (1L<<27)
static const char*M="1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB";
int W[6][2],D[6][2],S[6][2];
int main(int argc,char**argv){
 long T0=atol(argv[1]),NV=atol(argv[2]); int N0=atoi(argv[3]); long DUMP=atol(argv[4]); long CF=argc>5?atol(argv[5]):0;
 for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=M+7*i+3*b; if(t[0]=='-')S[i][b]=-1; else {W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]-'A';}}
 unsigned char*tp=calloc(CAP,1); long head=CAP/2,lo=head,hi=head; int st=0; long vis=0; long mn=head; unsigned long long k=0;
 const char*WD="10111010";
 for(;;){int y=tp[head];int ns=S[st][y]; if(ns<0){printf("HALT vis %ld step %llu\n",vis,k);return 0;}
  tp[head]=W[st][y]; head+=D[st][y]; st=ns; k++;
  if(head<mn)mn=head; if(head<lo)lo=head;
  if(head>hi){hi=head; if(st==1){ vis++;
    long q=head-1; long n=0; for(;;){int ok=1; for(int j=0;j<8;j++) if(tp[q-j]!=WD[j]-'0'){ok=0;break;} if(!ok)break; q-=8;n++;}
    if(vis>=T0){ printf("%ld %ld %ld %ld %llu\n",vis,mn-lo,q-lo+1,n,k);
      if(DUMP && vis%DUMP==0){ printf("TAPE "); for(long p=lo;p<=q;p++)putchar('0'+tp[p]); putchar('\n');} }
    if(N0 && vis>=CF && n>N0){ long n2=N0+((n-N0)%4); long d=(n-n2)*8; if(d>0){ for(long p=q+1;p<=head-d+0;p++){} 
        /* move cells q+1+d .. head down by d? we want to delete d block cells right after q */
        for(long p=q+1;p+d<=head;p++) tp[p]=tp[p+d]; for(long p=head-d+1;p<=head;p++)tp[p]=0; head-=d; hi=head; } }
    mn=head;
    if(vis>=T0+NV)return 0; } }
 }
}
