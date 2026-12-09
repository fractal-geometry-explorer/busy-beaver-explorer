// rowend/rle.c with a planted far end: FAR=<bits> puts that word string after the row instead of the row-end word 1000;
// verbose 3 prints what follows the longest 1001 run (std = only block digits and zero words). Exact sends, run-length tape.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static const int W_[6][2]={{1,1},{1,0},{1,1},{1,0},{1,0},{0,0}};
static const int M_[6][2]={{1,1},{-1,-1},{1,-1},{1,-1},{1,1},{0,1}};
static const int N_[6][2]={{1,5},{2,1},{4,3},{4,1},{0,4},{-1,2}};
#define CAP 4000000
typedef struct { uint8_t w; long long c; } Tok;   // w: 4 bits, b0 = leftmost cell (bit 3 of w)
static Tok T[CAP]; static int nt;
static int bit(uint8_t w,int i){ return (w>>(3-i))&1; }
static uint8_t setb(uint8_t w,int i,int b){ return b? (w|(1<<(3-i))) : (w&~(1<<(3-i))); }
static void ins(int i,Tok x){ if(nt+1>=CAP){fprintf(stderr,"cap\n");exit(1);} memmove(T+i+1,T+i,(nt-i)*sizeof(Tok)); T[i]=x; nt++; }
static void del(int i){ memmove(T+i,T+i+1,(nt-i-1)*sizeof(Tok)); nt--; }
static void norm(){ int j=0; for(int i=0;i<nt;i++){ if(j>0 && T[j-1].w==T[i].w && (T[i].w==9||T[i].w==7||T[i].w==6||T[i].w==13)) T[j-1].c+=T[i].c; else T[j++]=T[i]; } nt=j; }
#define PAD 12
static char err[80];
// returns zero words found at the left after the send minus PAD, or -1000 on error
static long long steps;
static int send(int st, int arrive_pad_marks){
  // prepend PAD tokens
  uint8_t pw = arrive_pad_marks? 0xD : 0x6;   // 1101 or 0110
  for(int i=0;i<PAD;i++) ins(0,(Tok){pw,1});
  int ti = arrive_pad_marks? PAD : 0, b=0;
  long long s=0;
  while(1){
    if(ti<0) break;
    if(ti>=nt){ ins(nt,(Tok){0,1}); }
    Tok *k=&T[ti];
    if(k->c>1){
      if(b==0 && st==5 && k->w==9){ k->w=7; ti++; b=0; s+=4; continue; }
      if(b==3 && st==2 && k->w==7){ k->w=9; ti--; b=3; s+=4; continue; }
      if(b==0 && st==4 && k->w==6){ k->w=13; ti++; b=0; s+=4; continue; }
      if(b==3 && st==1 && k->w==13){ k->w=6; ti--; b=3; s+=4; continue; }
      // split one word off
      if(b==0){ k->c--; ins(ti,(Tok){k->w,1}); }
      else { k->c--; ins(ti+1,(Tok){T[ti].w,1}); ti++; }
      continue;
    }
    int x=bit(k->w,b), nx=N_[st][x];
    if(nx<0){ strcpy(err,"HALT"); return -1000; }
    k->w=setb(k->w,b,W_[st][x]); b+=M_[st][x]; st=nx;
    if(b<0){ ti--; b=3; } else if(b>3){ ti++; b=0; }
    if(++s>2000000000LL){ strcpy(err,"long"); return -1000; }
  }
  steps+=s;
  if(st!=1&&st!=3){ sprintf(err,"return in %c",'A'+st); return -1000; }
  norm(); long long z=0; if(nt>0 && T[0].w==6){ z=T[0].c; del(0); }
  while(nt>0 && T[nt-1].w==0) nt--;
  norm();
  return (int)(z-PAD);
}
static void show(FILE*f,int lim){
  for(int i=0;i<nt && i<lim;i++){
    uint8_t w=T[i].w; const char*d=0;
    switch(w){case 8:d="0";break;case 9:d="1";break;case 11:d="2";break;case 0:d="0*";break;case 1:d="1*";break;case 3:d="2*";break;}
    if(d) fprintf(f,"%s",d); else fprintf(f,"[%d%d%d%d]",bit(w,0),bit(w,1),bit(w,2),bit(w,3));
    if(T[i].c>1) fprintf(f,"^%lld",T[i].c);
    fprintf(f," ");
  }
  if(nt>lim) fprintf(f,"...(%d toks)",nt);
  fprintf(f,"\n");
}
static unsigned long long rs=88172645463325252ULL;
static unsigned long long rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
int main(int argc,char**argv){
  // args: seed epochs N0 rho front(12 chars) [verbose]
  long long seed=atoll(argv[1]); int E=atoi(argv[2]); double N0=atof(argv[3]); double rho=atof(argv[4]);
  const char*fr=argv[5]; int verbose=argc>6?atoi(argv[6]):1;
  rs+=seed*2654435761ULL; for(int i=0;i<10;i++) rnd();
  double alpha=1.0+(rnd()%1000000)/1e6;
  nt=0; for(int i=0;i+4<=(int)strlen(fr);i+=4){ uint8_t w=0; for(int j=0;j<4;j++) w=w*2+(fr[i+j]-'0'); ins(nt,(Tok){w,1}); }
  long long m0=(long long)(rho*2*N0/9); if(m0<1)m0=1;
  ins(nt,(Tok){9,m0}); { const char*fa=getenv("FAR"); if(!fa){ ins(nt,(Tok){8,1}); } else { int L=strlen(fa); for(int i=0;i+4<=L;i+=4){ uint8_t w=0; for(int j=0;j<4;j++) w=w*2+(fa[i+j]-'0'); ins(nt,(Tok){w,1}); } } } norm(); // row then a 1 cell
  long long ztot=0;
  for(int k=0;k<E;k++){
    long long c,N; int arr=rnd()%2;
    if(getenv("FLAT")){ long long cmax=atoll(getenv("FLAT")); c=1+rnd()%cmax; N=(long long)N0+rnd()%9; }
    else { c=(long long)(alpha*(double)(1LL<<k)); N=(long long)(N0*(double)(1LL<<k))+rnd()%9; }
    for(long long i=0;i<c;i++){ int z=send(0,1); if(z==-1000){ printf("BAD %s epoch %d carry %lld\n",err,k,i); return 0;} ztot+=z; }
    if(arr){ ins(0,(Tok){0x2,1}); ins(0,(Tok){0xE,1}); }
    for(long long i=0;i<N;i++){ int z=send(4,0); if(z==-1000){ printf("BAD %s epoch %d send %lld\n",err,k,i); show(stdout,40); return 0;} ztot+=z; }
    if(verbose==3){ int i=0; long long R=0; for(int q=0;q<nt;q++) if(T[q].w==9 && T[q].c>R){R=T[q].c;i=q;}
      printf("%d c=%lld arr=%d : ",k,c,arr); int bad=0;
      for(int q=i+1;q<nt;q++){ uint8_t w=T[q].w; if(q>i+1 && !(w==3||w==1||w==7||w==6)) bad=1; }
      printf("%s ",bad?"NONSTD":"std");
      for(int q=i+1;q<nt && q<i+40;q++){ uint8_t w=T[q].w; printf("%d%d%d%d",bit(w,0),bit(w,1),bit(w,2),bit(w,3)); if(T[q].c>1) printf("^%lld",T[q].c); printf(" ");} printf("\n"); }
    else if(verbose==2){ // print far structure summary only
      int i=0; while(i<nt && !(T[i].w==11 && i+1<nt && (T[i+1].w==7||T[i+1].w==3||T[i+1].w==1))) i++;
      int j=i+1; while(j<nt && (T[j].w==7||T[j].w==3||T[j].w==1)) j++;
      int other=0; for(int q=j;q<nt;q++) if(T[q].w!=6) other++;
      printf("%d B=%d other=%d toks=%d\n",k,j-i-1,other,nt);
    } else if(verbose){ printf("%d c=%lld arr=%d N=%lld z=%lld : ",k,c,arr,N,ztot); show(stdout,60); }
  }
  printf("DONE steps=%lld\n",steps);
}
