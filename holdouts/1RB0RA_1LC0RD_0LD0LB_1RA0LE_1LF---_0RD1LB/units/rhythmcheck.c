// Independent check of the automata of depth.py (use level M for M units): plain simulation of the left edge and M random units at random long gaps in
// alternating background, no right end.  A marker stands 60 cells behind the last unit.  Each time the head passes it to
// the right, its phase is noted (index in A1 A0 B1 D0) and the head is sent back.  The differences of the phases mod 4
// must be a word of the automaton.  After TURNS passes or when two units come closer than 60 cells the tape is done.
// With a seventh argument it goes on when units vanish (111 and 000 do).
// l instead of v: the same, but the head starts at the left end, and the units with side 0 are used (rowrhythms.py N L).
// With l and groups.txt one of the M units, at a random place, is a group of that list (rowgroups.cpp).  Its parts may be close, so
// nothing stops a tape there: keep TURNS small, the gaps start with 300 cells or more.
// usage: rhythmcheck LEVEL_M.txt units.txt M TAPES TURNS SEED [v|l [groups.txt]]      build: gcc -O3 -march=native -o rhythmcheck rhythmcheck.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,0},{0,0},{1,0},{1,0},{0,1}},M[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}},N[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static unsigned long long x=88172645463325252ULL; static unsigned rnd(void){ x^=x<<13; x^=x>>7; x^=x<<17; return x>>33; }
int main(int c,char**v){ static int R[60000][4]; int left=c>7&&v[7][0]=='l'; int nr,n=0,sd; FILE*f=fopen(v[1],"r"); if(fscanf(f,"%d",&nr)!=1) return 1; for(int i=0;i<nr;i++) for(int a=0;a<4;a++) if(fscanf(f,"%d",&R[i][a])!=1) return 1;
  static char u[64][64],gp[2000][1000],b[1000]; f=fopen(v[2],"r"); while(fscanf(f,"%63s %d",b,&sd)==2) if(sd==!left) strcpy(u[n++],b);
  int ng=0; if(c>8){ f=fopen(v[8],"r"); while(ng<2000&&fscanf(f,"%999s %d",b,&sd)==2) if(sd==!left) strcpy(gp[ng++],b); }
  int m=atoi(v[3]),K=atoi(v[4]),TN=atoi(v[5]); x^=atoll(v[6])*0x9E3779B97F4A7C15ULL; for(int i=0;i<20;i++) rnd(); int S=1<<14; unsigned char*t=malloc(2*S); long words=0,bad=0,halt=0,odd=0,met=0;
  for(int k=0;k<K;k++){ memset(t,0,2*S); int p=S; t[p++]=1; int at=ng?rnd()%m:-1; for(int i=0;i<m;i++){ char*w=i==at?gp[rnd()%ng]:u[rnd()%n]; int g=300+rnd()%200; if((t[p-1]==(w[0]-'0'))!=(g&1)) g++; for(int q=0;q<g;q++){ t[p]=1-t[p-1]; p++; } for(char*z=w;*z;z++) t[p++]=*z-'0'; }
    int X=p+60; for(;p<2*S;p++) t[p]=1-t[p-1];
    int q=X-1; if(left){ q=S+20; for(int y=S+1;y<=q;y++) t[y]^=1; } else for(int y=X;y<2*S;y++) t[y]^=1; int s=t[q]?2:1, st=0, last=-1, done=0; long lim=200000000;
    while(done<TN&&lim--){ if(q>=X){ int a=t[q],ix=s==0?(a?0:1):s==1&&a?2:s==3&&!a?3:-1; if(ix<0){ odd++; break; }
          if(last>=0){ int d=((ix-last)%4+4)%4; st=R[st][d]; if(st<0){ bad++; break; } words++; } last=ix; done++;
          // units closer than 60 cells?  walls between S and X
          int pw=-1,cl=0,big=0; for(int y=S+1;y<X-1;y++) if(t[y]==t[y+1]){ if(pw>=0&&y-pw>16) { if(y-pw<60) cl=1; big++; } pw=y; } if(!ng&&(cl||(c<8&&big<m-1))){ met++; break; }
          q=X-1; s=t[q]?2:1; continue; }
      int a=t[q],y=N[s][a]; if(y<0){ halt++; break; } t[q]=W[s][a]; q+=M[s][a]; s=y; } }
  printf("M=%d: %d tapes, %ld phase differences read, outside the automaton %ld, halts %ld, not travelling at the marker %ld, stopped because units met %ld\n",m,K,words,bad,halt,odd,met); }
