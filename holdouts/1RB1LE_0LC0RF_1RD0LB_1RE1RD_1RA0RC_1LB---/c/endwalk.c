/* endwalk.c: random-bit walks of the right-end system of lean/EndReduce.lean (`EndSafe`), in C.
 *
 *   endwalk MACHINE FSX D U0 WALKS ROUNDS SEED
 *
 * FSX are the first, second and exit states of the visit (EAC for this machine, BCE for 1RB1RA_... and 1RB0RD_...),
 * U0 the first right end (1011 here, 10100101 for the two others).  Each round trip draws a bit c, runs the visit
 * (window: pending letter 0111, then 1 0 u, head on the 1 in the first state if c else the second) until the head
 * leaves the window on the left, and checks the form `Visit` requires: exit state, then 0 !c 0 1 0 u'.  A halt or a
 * wrong exit is reported.  It also counts the visits in which state D reads a 1 with a 1 on its right (the mirror
 * image of `1 D>1` of the G08 pair 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE / 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE;
 * D here, A for the two other machines).  Agrees with `py/endreduce.py` (same right end after 400 visits on a
 * dumped bit sequence).  Bits: xorshift64, seeded by SEED.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned long long rs=88172645463325252ULL; static int rbit(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs&1;}
int main(int argc,char**argv){const char*m=argv[1];int F=argv[2][0]-'A',S=argv[2][1]-'A',X=argv[2][2]-'A',D=argv[3][0]-'A';
 const char*u0=argv[4]; int walks=atoi(argv[5]),rounds=atoi(argv[6]); rs+=atoi(argv[7]);
 int W[6][2],Mv[6][2],Sx[6][2];for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=m+7*q+3*b;
 if(p[2]=='-'){Sx[q][b]=-1;continue;}W[q][b]=p[0]-'0';Mv[q][b]=p[1]=='R'?1:-1;Sx[q][b]=p[2]-'A';}
 int L=1<<22; unsigned char*t=malloc(L);
 long badv=0,visits=0,fails=0; long maxu=0; long firstbad=-1;
 int end=0; for(int w=0;w<walks;w++){
  memset(t,0,L); int ul=strlen(u0);

  t[0]=0;t[1]=1;t[2]=1;t[3]=1;t[4]=1;t[5]=0; for(int i=0;i<ul;i++)t[6+i]=u0[i]-'0'; end=6+ul;
  for(int r=0;r<rounds;r++){
   int c=rbit(); int q=c?F:S; long h=4; int bad=0; visits++;
   for(;;){ if(h<0)break; int x=t[h]; if(q==D&&x==1&&t[h+1]==1)bad=1;
     int s=Sx[q][x]; if(s<0){printf("HALT walk %d round %d\n",w,r);return 1;}
     t[h]=W[q][x]; h+=Mv[q][x]; q=s; if(h+3>=L){printf("too long\n");return 1;} if(h+1>end)end=h+1; }
   // exited left in q; window t[0..] = r' : must be 0 !c 0 1 0 then u'
   if(!(q==X&&t[0]==0&&t[1]==!c&&t[2]==0&&t[3]==1&&t[4]==0)){fails++;printf("FAIL walk %d round %d\n",w,r);break;}
   if(bad){badv++; if(firstbad<0)firstbad=r;}
   // new window: 0111 10 u' where u' = t[5..end)
   memmove(t+6,t+5,end-5+1); end++; t[0]=0;t[1]=1;t[2]=1;t[3]=1;t[4]=1;t[5]=0;
   while(end>6&&t[end-1]==0)end--;
   if(end-6>maxu)maxu=end-6;
  }
 }
 printf("%s visits %ld fails %ld visits-with-pattern %ld (first at round %ld) longest u %ld\n",m,visits,fails,badv,firstbad,maxu);}
