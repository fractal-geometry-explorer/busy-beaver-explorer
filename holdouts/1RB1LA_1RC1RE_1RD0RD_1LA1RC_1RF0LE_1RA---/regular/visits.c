// Random left tapes made of the pairs 10 and 11 (as the words 101011, 10, 11) and a checkpoint end; counts, per visit
// of the head to the blank left end, how many tapes got there and how many halted before the next visit.
//   gcc -O2 -o visits visits.c && ./visits SEED TAPES WORDS MAXSTEPS 0
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char*T[]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
#define N 400000
static unsigned char t[N];static long E[100],H[100];
int main(int c,char**v){srand48(atoi(v[1]));int nt=atoi(v[2]),k=atoi(v[3]);long ms=atol(v[4]);int mode=atoi(v[5]);
 int w[6][2],d[6][2],s[6][2];for(int i=0;i<6;i++)for(int j=0;j<2;j++){const char*p=T[i]+3*j;if(p[0]=='-')w[i][j]=-1;else{w[i][j]=p[0]-'0';d[i][j]=p[1]=='R'?1:-1;s[i][j]=p[2]-'A';}}
 long halts=0,off=0,lim=0;long hist[8]={0};int shown=0;
 for(int q=0;q<nt;q++){memset(t,0,N);int p=100000,p0=p;char desc[4000]="";
  for(int i=0;i<k;i++){const char*x;int r=lrand48()%10;
   if(mode==0){x=r<5?"101011":r<8?"10":"11";}
   else if(mode==1){x=r<5?"101011":r<9?"10":"1111";}
   else if(mode==2){static const char*Y[]={"101011","10","10111111","1010101111","1011111111"};x=Y[r<4?0:r<7?1:r<8?2:r<9?3:4];}
   else x=(lrand48()&1)?"1":"0";
   strcat(desc,x);strcat(desc," ");
   for(;*x;x++)t[p++]=*x-'0';}
  const char*e="1010111111111";for(;*e;e++)t[p++]=*e-'0'; // u a 1^7 | 11 -> 1^9
  p-=2;p--; p++; int st=0;long n=0;int res=0;int lo=p0;long ln=-1000;int ev=0;
  for(;n<ms;n++){int y=t[p];if(w[st][y]<0){res=1;break;}t[p]=w[st][y];p+=d[st][y];st=s[st][y];if(p>lo+60)ln=1; if(p<lo){lo=p;if(ln==1){ev++;if(ev<100)E[ev]++;} ln=0;}if(p>N-5){res=0;break;}}
  if(res==1){halts++;H[ev<100?ev:99]++;}else if(res==2)off++;else lim++;
 }
 for(int i=0;i<12;i++)printf("ev%d: reached %ld halted-after %ld\n",i,i?E[i]:nt,H[i]);printf("mode %d: halts %ld, left the tiles on the left %ld, step limit %ld\n",mode,halts,off,lim);}
