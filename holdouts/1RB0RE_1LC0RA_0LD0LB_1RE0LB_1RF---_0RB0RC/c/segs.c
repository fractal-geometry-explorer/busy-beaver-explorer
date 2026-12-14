// segs: the accelerated run of c/accel.c, printing the tape as a list of segment tokens after every batch of
// proved sweeps.  Used by py/macro_check.py (the macro map against the exact run) and py/small_halts.py.
//
// The table is that of 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC; START=E or START=D gives the runs of its two
// same-table siblings 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA (state E) and
// 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB (state D), in this machine's state names.
//
// Batches: whenever A is at the right end of the tape on blank and one of the two sweep rules of lean/Rules.lean
// applies (sweep: L 1^4 (10)^y 0 1 0 0 (10)^c A> ; sweep_p: L 1^2 (10)^y A>), all the sweeps the ones allow are
// done at once with the proved step counts; everything else is single steps, so the run is exact.
//
// Output after each batch (with LOG=1):  "S <step> k=<sweeps> | tokens", where the tape, from its leftmost 1, is
// cut into tokens  x.p = 1^(x+1) 0 (10)^p 0  (the last token has no closing 0 and is marked |end; a run of extra
// zeros after a token is printed as +0^z).
//
// usage: gcc -O2 -o segs segs.c
//        LOG=1 ./segs MAXSTEPS                  run from blank tape
//        INITF=file NB=n ./segs MAXSTEPS        start from the tape in `file` (a string of 0/1, head in state A on
//                                               the blank cell right of it) and stop after n batches; prints the
//                                               tokens and the raw tape ("R ...") at that point
// It needs 2 GB of memory for the tape; 1.4e16 steps take about 10 s.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef __uint128_t u128;
#define CAP (1L<<31)
#define BASE 1000L
static unsigned char *t;
static void p128(u128 v){char b[50];int i=49;b[i]=0;if(!v){putchar('0');return;}while(v){b[--i]='0'+v%10;v/=10;}fputs(b+i,stdout);}
static void dumpseg(long hi,u128 steps,u64 k){
  printf("S ");p128(steps);printf(" k=%llu |",(unsigned long long)k);
  long j=10; while(j<hi&&t[j]==0)j++;
  while(j<hi){ long r=0,p=0; while(j<hi&&t[j]==1){r++;j++;}
    if(j>=hi){printf(" END1^%ld",r);break;}
    j++;
    while(j+1<hi&&t[j]==1&&t[j+1]==0){p++;j+=2;}
    if(j>=hi){printf(" %ld.%ld|end",r-1,p);break;}
    if(t[j]!=0){printf(" ?%ld.%ld",r,p);continue;}
    j++; printf(" %ld.%ld",r-1,p);
    long z=0; while(j<hi&&t[j]==0){z++;j++;} if(z) printf("+0^%ld",z);
  } printf("\n"); }
static void raw(long hi){printf("R ");for(long q=BASE;q<hi;q++)putchar(48+t[q]);printf("\n");}
int main(int argc,char**argv){
  const char*m="1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC";
  double MAX=atof(argv[1]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[0]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
  t=calloc(CAP,1); long pos=BASE, hi=pos; int st=getenv("START")?getenv("START")[0]-'A':0; u128 steps=0; long long nb=0;
  long long NB=getenv("NB")?atoll(getenv("NB")):-1; int LOG=getenv("LOG")!=0;
  if(getenv("INITF")){FILE*fi=fopen(getenv("INITF"),"r"); if(!fi){perror("INITF");return 2;} int ch; while((ch=fgetc(fi))!=EOF) if(ch=='0'||ch=='1') t[pos++]=ch-'0'; fclose(fi); hi=pos;}
  while((double)steps<MAX){
    if(st==0&&pos>=hi&&t[pos]==0){
      long j=pos-1; u64 c=0; while(t[j]==0&&t[j-1]==1){c++;j-=2;}
      int done=0; u64 k=0;
      if(c>=1&&t[j]==0&&t[j-1]==0&&t[j-2]==1&&t[j-3]==0){
        long j2=j-4; u64 y=0; while(t[j2]==0&&t[j2-1]==1){y++;j2-=2;} u64 x=0; while(t[j2]==1){x++;j2--;}
        if(y>=2&&x>=4){k=x/4; steps+=(u128)k*(8*y+4*c+18)+(u128)10*k*(k-1);
          long w=j2+1; for(u64 i=0;i<x-4*k;i++)t[w++]=1; for(u64 i=0;i<y+2*k;i++){t[w++]=1;t[w++]=0;} t[w++]=0;t[w++]=1;t[w++]=0;t[w++]=0;
          for(u64 i=0;i<c+k;i++){t[w++]=1;t[w++]=0;} pos=w; hi=w; done=1;}
      } else if(c>=1&&t[j]==1){ u64 y=c; long j2=j; u64 x=0; while(t[j2]==1){x++;j2--;}
        if(x>=2){k=x/2; steps+=(u128)k*(4*y+6)+(u128)4*k*(k-1);
          long w=j2+1; for(u64 i=0;i<x-2*k;i++)t[w++]=1; for(u64 i=0;i<y+2*k;i++){t[w++]=1;t[w++]=0;} pos=w; hi=w; done=1;}
      }
      if(done){ nb++;
        if(NB>=0&&nb>=NB){dumpseg(hi,steps,k);raw(hi);return 0;}
        if(LOG)dumpseg(hi,steps,k);
        if(hi>CAP-100){printf("cap\n");return 1;}
        continue; }
    }
    int r=t[pos]; int q=ns[st][r]; if(q<0){printf("HALT at step ");p128(steps);printf("\n");return 0;}
    t[pos]=nw[st][r]; pos+=mv[st][r]; st=q; steps++; if(pos>hi)hi=pos; if(pos<10){printf("left edge\n");return 1;}
  }
  printf("end: steps ");p128(steps);printf(" batches %lld\n",nb);
  return 0;}
