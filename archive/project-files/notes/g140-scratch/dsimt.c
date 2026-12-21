// direct simulator for 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB
// reads tape string (0/1) on stdin line; head starts one cell left of it in state D.
// runs until state D with all cells <= head blank AND tape matches digit format; prints steps and tape. halts -> "HALT".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<28)
static unsigned char T[N];
int nst[6][2]={{1,5},{2,5},{-1,3},{4,1},{0,0},{0,1}};
int wr[6][2]={{1,0},{1,1},{0,1},{0,0},{0,0},{0,1}};
int mv[6][2]={{1,-1},{-1,1},{0,-1},{-1,-1},{1,-1},{1,1}};
static char buf[1<<27];
int ok(long lo,long hi){ // check format 11 011 (0011 (011)*)*  from lo..hi (lo first 1)
  long i=lo; if(!(T[i]&&T[i+1]))return 0; i+=2;
  if(!(T[i]==0&&T[i+1]&&T[i+2]))return 0; i+=3;
  while(i<=hi){ if(T[i]==0&&T[i+1]==0&&T[i+2]&&T[i+3]) i+=4; else if(T[i]==0&&T[i+1]&&T[i+2]) i+=3; else return 0; }
  return i==hi+1;
}
int main(int argc,char**argv){
  long maxsteps=atol(argv[1]);
  if(!fgets(buf,sizeof buf,stdin))return 1;
  long L=strlen(buf); while(L&&(buf[L-1]=='\n'))L--;
  long off=N/2; for(long i=0;i<L;i++)T[off+i]=buf[i]-'0';
  long h=off-1, lo=off, hi=off+L-1; int s=3; long steps=0;
  while(steps<maxsteps){
    int c=T[h]; int ns=nst[s][c];
    if(ns<0){printf("HALT %ld\n",steps);return 0;}
    T[h]=wr[s][c]; if(wr[s][c]){ if(h<lo)lo=h; if(h>hi)hi=h; }
    h+=mv[s][c]; s=ns; steps++;
    if(h<=0||h>=N-1){printf("OOB\n");return 0;}
    if(getenv("TR") && s==1 && h>hi){ printf("%ld ",steps); for(long i=lo;i<=hi;i++)putchar(48+T[i]); putchar(10);} if(s==3 && h<lo){
      while(lo<=hi && !T[lo])lo++; while(hi>=lo&&!T[hi])hi--;
      if(h<lo && ok(lo,hi)){
        printf("%ld ",steps); for(long i=lo;i<=hi;i++)putchar('0'+T[i]); putchar('\n'); return 0;}
    }
  }
  printf("LIMIT\n"); return 0;
}
