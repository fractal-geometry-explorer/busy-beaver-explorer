// One epoch on an end X (cells), row of m 1001-words behind (then 1, blank): c A-carries (entering X, with 1101 marks
// in front), optional arrival (1110 0010 in front), N E-sends (through PAD zero words). Prints the fronts seen in
// the last K sends and the zero words gained, or BAD <reason>.
// stdin lines: X c arr N K   -> one output line per input line
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// states A..F = 0..5 ; T[st][b] = (write, move, next)
static const int W_[6][2]={{1,1},{1,0},{1,1},{1,0},{1,0},{0,0}};
static const int M_[6][2]={{1,1},{-1,-1},{1,-1},{1,-1},{1,1},{0,1}};
static const int N_[6][2]={{1,5},{2,1},{4,3},{4,1},{0,4},{-1,2}};
#define PAD 12
#define CAP (1<<20)
static unsigned char t[CAP]; static int len; static long long m;
static char err[64];
// tape t[0..len) = pre + X; returns new start of X (after stripping zero words) via globals
static int send_(int st, int h){
  long long s=0;
  while(h>=0){
    if(h==len){
      if(st==5){ m++; st=2; h=len-1; continue; }
      if(m==0){ strcpy(err,"row used up"); return -1; }
      if(len+4>=CAP){ strcpy(err,"too long"); return -1; }
      t[len]=1;t[len+1]=0;t[len+2]=0;t[len+3]=1; len+=4; m--;
    }
    int b=t[h], nx=N_[st][b];
    if(nx<0){ strcpy(err,"HALT"); return -1; }
    t[h]=W_[st][b]; h+=M_[st][b]; st=nx;
    if(++s>50000000LL){ strcpy(err,"long send"); return -1; }
  }
  if(st!=1&&st!=3){ sprintf(err,"return in %c",'A'+st); return -1; }
  return 0;
}
static unsigned char X[CAP]; static int xl;
static int zw(const unsigned char*p){return p[0]==0&&p[1]==1&&p[2]==1&&p[3]==0;}
static int rw(const unsigned char*p){return p[0]==1&&p[1]==0&&p[2]==0&&p[3]==1;}

static FILE*sf;
static void dumpsig(int st){
  if(!sf) return;
  char b[512]; int n=0; int i=0; int ntok=0; int in1=0;
  b[n++]=st==4?'E':'A'; b[n++]=' ';
  for(i=0;i+4<=xl && ntok<10 && n<480;i+=4){
    unsigned char*p=X+i; int v=p[0]*8+p[1]*4+p[2]*2+p[3];
    if(v==9){ if(!in1){ b[n++]='1';b[n++]='+';b[n++]=' '; in1=1; ntok++;} continue; }
    in1=0; ntok++;
    const char*d=0;
    switch(v){case 8:d="0";break;case 11:d="2";break;case 0:d="0*";break;case 1:d="1*";break;case 3:d="2*";break;}
    if(d){ while(*d) b[n++]=*d++; } else { b[n++]='[';for(int q=0;q<4;q++)b[n++]='0'+p[q];b[n++]=']'; }
    b[n++]=' ';
  }
  if(i+4<=xl) { b[n++]='.';b[n++]='.'; }
  b[n]=0; fprintf(sf,"%s\n",b);
}
static int dosend(int st, long long *z){ // st st 0 = A (marks in front), 4 = E (zero words in front)
  int pre=4*PAD;
  for(int i=0;i<PAD;i++){ unsigned char *p=t+4*i; if(st==4){p[0]=0;p[1]=1;p[2]=1;p[3]=0;} else {p[0]=1;p[1]=1;p[2]=0;p[3]=1;} }
  dumpsig(st);
  memcpy(t+pre,X,xl); len=pre+xl;
  if(send_(st, st==4?0:pre)<0) return -1;
  int k=0; while(k+4<=len && zw(t+k)) k+=4;
  if(k==0){ strcpy(err,"ate pad"); return -1; }
  *z += k/4-PAD;
  // strip trailing row words
  int e=len; while(e-4>=k && rw(t+e-4)){ e-=4; m++; }
  xl=e-k; memcpy(X,t+k,xl);
  return 0;
}
// front: cut at the first word-aligned 1001 1001 1001, then strip trailing words in {1000,1001,1011}
static int frontlen(){
  int w=xl/4, cut=w;
  for(int i=0;i+3<=w;i++){ if(rw(X+4*i)&&rw(X+4*i+4)&&rw(X+4*i+8)){cut=i;break;} }
  while(cut>0){ unsigned char*p=X+4*(cut-1); int ad=(p[0]==1&&p[1]==0&&((p[2]==0&&p[3]==0)||(p[2]==0&&p[3]==1)||(p[2]==1&&p[3]==1))); if(!ad)break; cut--; }
  return cut*4;
}
int main(){ sf=fopen("sig.out","w");
  static char line[CAP+100];
  while(fgets(line,sizeof line,stdin)){
    char xs[CAP]; long long c; int arr; long long N; int K;
    if(sscanf(line,"%s %lld %d %lld %d",xs,&c,&arr,&N,&K)!=5) continue;
    if(strcmp(xs,"-")==0) xs[0]=0;
    xl=strlen(xs); for(int i=0;i<xl;i++) X[i]=xs[i]-'0';
    m=1000000000LL; long long z=0; int bad=0;
    for(long long i=0;i<c && !bad;i++) if(dosend(0,&z)<0) bad=1;
    if(!bad && arr){ memmove(X+8,X,xl); unsigned char a[8]={1,1,1,0,0,0,1,0}; memcpy(X,a,8); xl+=8; }
    // fronts in the last K sends (distinct, up to 64)
    static char fr[64][4096]; int nf=0, over=0;
    for(long long j=0;j<N && !bad;j++){
      if(dosend(4,&z)<0){bad=1;break;}
      if(j>=N-K){
        int fl=frontlen(); char buf[4096]; if(fl>4000){over=1;continue;}
        for(int i=0;i<fl;i++) buf[i]='0'+X[i]; buf[fl]=0;
        int f=0; for(int q=0;q<nf;q++) if(!strcmp(fr[q],buf)){f=1;break;}
        if(!f){ if(nf<64) strcpy(fr[nf++],buf); else over=1; }
      }
    }
    if(bad){ printf("BAD %s\n",err); }
    else if(K<0){ printf("X %lld ",z); if(xl==0) putchar('-'); for(int i=0;i<xl;i++) putchar('0'+X[i]); printf("\n"); }
    else if(over){ printf("UNSETTLED %d\n",xl/4); }
    else { printf("OK %lld",z); for(int q=0;q<nf;q++) printf(" %s",fr[q][0]?fr[q]:"-"); printf("\n"); }
    fflush(stdout);
  }
  return 0;
}
