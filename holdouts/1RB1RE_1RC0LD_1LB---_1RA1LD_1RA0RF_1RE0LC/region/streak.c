// streak.c: batch.c plus, per run, the longest run of rounds that lost a block word, losses and gains ("S max nl ng").
// Each stdin line "R k rounds" -> runs the exact pair machine (accelerated, as psim.c) from R (0011)^k E> ;
// prints per line: "H round state+symbol minh escaped k=K" (halt) | "E round minh 0 k=K" (the head reached the left end of R)
//   | "OK rounds minh escaped k=K" | "M ..." (move cap).  minh = lowest stack height reached (pairs of R never read below it).
// usage: batch [esc [maxmoves]]   esc given: at the left end keep going on blank tape instead of stopping (A, C, F moves possible)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "../c/tab.h"
#define CAP (1<<24)
static int32_t *Ls,*Lc,*Rs,*Rc; static long ln,rn;
static inline void pushL(int s){Ls[ln]=s;Lc[ln]=0;ln++;}
static inline void pushR(int s){Rs[rn]=s;Rc[rn]=0;rn++;}
static char buf[1<<24];
#define DECL

static long minh;

static long P=-1;
static long lastk2=-1, streak=0, maxstreak=0, nl=0,ng=0;
static void feats(long round,long k){ if(lastk2>=0){ long d=k-lastk2; if(d<0){streak++; nl++; if(streak>maxstreak)maxstreak=streak;} else {streak=0; if(d>0)ng++;} } lastk2=k; }
int main(int argc,char**argv){ int esc=argc>1; long maxmoves=argc>2?atol(argv[2]):100000000;
  Ls=malloc(4L*CAP);Lc=malloc(4L*CAP);Rs=malloc(4L*CAP);Rc=malloc(4L*CAP);
  long k0,maxr;
  while(scanf("%s %ld %ld",buf,&k0,&maxr)==3){
    ln=rn=0; for(char*p=buf;*p;p++) pushL(*p=='0'?0:*p=='1'?1:*p=='a'?2:3); if(k0){Ls[ln]=8;Lc[ln]=k0;ln++;}
    int st=4,dir=1; long round=-1; minh=ln; long lastk=k0; long moves=0; int escaped=0; const char*res=0;
    for(;;){
      if(dir==0){ int x;
        if(ln==0){ if(!esc){res="E";break;} x=3; escaped=1; }
        else if(Lc[ln-1]>0){
          if(st==3){ long n=Lc[ln-1]; ln--; if(rn>0&&Rc[rn-1]>0) Rc[rn-1]+=n; else {Rs[rn]=9;Rc[rn]=n;rn++;} if(ln<minh)minh=ln; continue; }
          if(--Lc[ln-1]==0)ln--; pushL(0);pushL(0);pushL(1);pushL(1); x=Ls[--ln];
        } else x=Ls[--ln];
        if(ln<minh)minh=ln;
        const int*t=LL[st][x]; if(t[0]<0){printf("H %ld %c%d %ld %d k=%ld\n",round,'A'+st,x,minh,escaped,lastk);res=0;goto next;}
        if(t[1])pushL(t[0]);else pushR(t[0]); dir=t[1]; st=t[2];
      } else { int x;
        if(rn==0){ x=3;
          if(st==4){ round++;
            long n=0; for(;;){ if(ln>=4&&Lc[ln-1]==0&&Lc[ln-2]==0&&Lc[ln-3]==0&&Lc[ln-4]==0&&Ls[ln-1]==1&&Ls[ln-2]==1&&Ls[ln-3]==0&&Ls[ln-4]==0){ln-=4;n++;} else if(ln>0&&Lc[ln-1]>0){n+=Lc[ln-1];ln--;} else break; }
            if(n){Ls[ln]=8;Lc[ln]=n;ln++;} lastk=n; feats(round,n); minh=ln;
            if(round>=maxr){res="OK";break;}
          }
        } else if(Rc[rn-1]>0){
          if(st==1&&ln>=3&&Lc[ln-1]==0&&Lc[ln-2]==0&&Lc[ln-3]==0&&Ls[ln-1]==1&&Ls[ln-2]==0&&Ls[ln-3]==0){
            long n=Rc[rn-1]; rn--; ln-=3; if(ln<minh)minh=ln; pushL(1); if(n>1){Ls[ln]=8;Lc[ln]=n-1;ln++;} pushL(0);pushL(0);pushL(1);pushL(0);pushL(0);pushL(1); continue; }
          if(--Rc[rn-1]==0)rn--; pushR(3);pushR(2);pushR(2);pushR(1); x=Rs[--rn];
        } else x=Rs[--rn];
        const int*t=RR[st][x]; if(t[0]<0){printf("H %ld %c%d %ld %d k=%ld\n",round,'A'+st,x,minh,escaped,lastk);goto next;}
        if(t[1])pushL(t[0]);else pushR(t[0]); dir=t[1]; st=t[2];
      }
      if(++moves>maxmoves){res="M";break;} if(ln>CAP-8||rn>CAP-8){res="X";break;}
    }
    printf("%s %ld %ld %d k=%ld S %ld %ld %ld\n",res,round,minh,escaped,lastk,maxstreak,nl,ng); lastk2=-1;streak=maxstreak=nl=ng=0;
    next: lastk2=-1;streak=maxstreak=nl=ng=0; fflush(stdout);
  }
}
