// Far end after the collision: trips (enter F on the first word, back in C off the left) and arrivals of the walking
// defect (words 1011 1000 put in front, two trips, two row words 1001 taken off), exact, on a run-length tape.
// Usage: gcc -O2 -o farc farc.c; ./farc SEED ARRIVALS MINTRIPS MAXTRIPS  (prints the far end before each arrival)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static const int W_[6][2]={{1,1},{1,0},{1,1},{1,0},{1,0},{0,0}};
static const int M_[6][2]={{1,1},{-1,-1},{1,-1},{1,-1},{1,1},{0,1}};
static const int N_[6][2]={{1,5},{2,1},{4,3},{4,1},{0,4},{-1,2}};
#define CAP 1000000
typedef struct { uint8_t w; long long c; } Tok;
static Tok T[CAP]; static int nt;
static int bit(uint8_t w,int i){ return (w>>(3-i))&1; }
static uint8_t setb(uint8_t w,int i,int b){ return b? (w|(1<<(3-i))) : (w&~(1<<(3-i))); }
static void ins(int i,Tok x){ if(nt+1>=CAP){fprintf(stderr,"cap\n");exit(1);} memmove(T+i+1,T+i,(nt-i)*sizeof(Tok)); T[i]=x; nt++; }
static void del(int i){ memmove(T+i,T+i+1,(nt-i-1)*sizeof(Tok)); nt--; }
static void norm(){ int j=0; for(int i=0;i<nt;i++){ if(j>0 && T[j-1].w==T[i].w && (T[i].w==9||T[i].w==7||T[i].w==6||T[i].w==13)) T[j-1].c+=T[i].c; else T[j++]=T[i]; } nt=j; }
static char err[80];
static int send(int st){ // head on word 0 cell 0; returns final state or -1
  int ti=0,b=0; long long s=0;
  while(1){
    if(ti<0) break;
    if(ti>=nt){ ins(nt,(Tok){0,1}); }
    Tok *k=&T[ti];
    if(k->c>1){
      if(b==0 && st==5 && k->w==9){ k->w=7; ti++; b=0; s+=4; continue; }
      if(b==3 && st==2 && k->w==7){ k->w=9; ti--; b=3; s+=4; continue; }
      if(b==0 && st==4 && k->w==6){ k->w=13; ti++; b=0; s+=4; continue; }
      if(b==3 && st==1 && k->w==13){ k->w=6; ti--; b=3; s+=4; continue; }
      if(b==0){ k->c--; ins(ti,(Tok){k->w,1}); }
      else { k->c--; ins(ti+1,(Tok){T[ti].w,1}); ti++; }
      continue;
    }
    int x=bit(k->w,b), nx=N_[st][x];
    if(nx<0){ strcpy(err,"HALT"); return -1; }
    k->w=setb(k->w,b,W_[st][x]); b+=M_[st][x]; st=nx;
    if(b<0){ ti--; b=3; } else if(b>3){ ti++; b=0; }
    if(++s>4000000000LL){ strcpy(err,"long"); return -1; }
  }
  while(nt>0 && T[nt-1].w==0 && T[nt-1].c>=1) nt--;
  norm();
  return st;
}
static void show(FILE*f,int lim){
  for(int i=0;i<nt && i<lim;i++){ uint8_t w=T[i].w; fprintf(f,"%d%d%d%d",bit(w,0),bit(w,1),bit(w,2),bit(w,3)); if(T[i].c>1) fprintf(f,"^%lld",T[i].c>=8?-1LL:T[i].c); fprintf(f," "); }
  if(nt>lim) fprintf(f,"...");
}
static unsigned long long rs=88172645463325252ULL;
static unsigned long long rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
int main(int argc,char**argv){
  long long seed=atoll(argv[1]); int E=atoi(argv[2]); long long M1=atoll(argv[3]), M2=atoll(argv[4]);
  rs+=seed*2654435761ULL; for(int i=0;i<10;i++) rnd();
  nt=0; uint8_t init[5]={11,3,3,3,3}; for(int i=0;i<5;i++) ins(nt,(Tok){init[i],1});
  for(int e=0;e<E;e++){
    long long K=M1+rnd()%(M2-M1+1);
    for(long long i=0;i<K;i++){ int r=send(5); if(r!=2){ printf("BAD trip %s r=%d epoch %d\n",err,r,e); show(stdout,30); printf("\n"); return 1; } }
    printf("A "); show(stdout,40); printf("\n");
    ins(0,(Tok){8,1}); ins(0,(Tok){11,1});
    for(int j=0;j<2;j++){ int r=send(5); if(r!=2){ printf("BAD arr %s r=%d epoch %d\n",err,r,e); show(stdout,30); printf("\n"); return 1; } }
    if(!(T[0].w==9 && T[0].c>=2)){ printf("BAD arrprefix epoch %d: ",e); show(stdout,30); printf("\n"); return 1; }
    T[0].c-=2; if(T[0].c==0) del(0);
  }
  printf("DONE\n");
}
