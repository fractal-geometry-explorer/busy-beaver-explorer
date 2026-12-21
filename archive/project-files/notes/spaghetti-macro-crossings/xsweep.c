/* xmacro: crossing-sequence screen on the compressed tape.  Like xseq.c, but at the start of every epoch the tape is
   parsed into macro tokens: a maximal repetition (w)^n with |w| <= P tokens and n >= K counts as one token, and the
   parse is repeated LEV times (level l works on the token string of level l-1, so blocks of blocks become one token).
   Only boundaries between final tokens (and boundaries of cells first visited during the epoch) are counted.
   usage: xmacro MACHINE STEPS [SIDE] [P] [K] [LEV] [MARGIN] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W (1<<24)
static unsigned char tape[W], keep[W];
static uint64_t hsh[W]; static unsigned short cnt[W];
#define HS (1<<23)
static uint64_t set1[HS], set2[HS]; static long n1,n2,nnew;
static int ins(uint64_t *s,uint64_t h){ if(!h)h=1; uint64_t i=(h*0x9E3779B97F4A7C15ULL)>>41; while(s[i]){ if(s[i]==h) return 0; i=(i+1)&(HS-1);} s[i]=h; return 1;}
static int has(uint64_t *s,uint64_t h){ if(!h)h=1; uint64_t i=(h*0x9E3779B97F4A7C15ULL)>>41; while(s[i]){ if(s[i]==h) return 1; i=(i+1)&(HS-1);} return 0;}
static int P=12,K=4,LEV=2;
/* token arrays */
static uint64_t tid[W/4+16], tid2[W/4+16]; static long tst[W/4+16], tst2[W/4+16]; /* start cell of token */
static long ntok; static double covered; static long ntokfinal, nmacro;
static void tokenize(long lo,long hi){
  long m=hi-lo+1; if(m>W/4) { fprintf(stderr,"too wide\n"); exit(1);}
  for(long i=0;i<m;i++){ tid[i]=tape[lo+i]+1; tst[i]=lo+i; } ntok=m;
  static unsigned char ismac[W/4+16], ismac2[W/4+16]; memset(ismac,0,m);
  for(int l=0;l<LEV;l++){
    long o=0,i=0;
    while(i<ntok){
      int bp=0; long bk=0;
      for(int p=1;p<=P && i+p<=ntok;p++){
        long k=1; while(i+(k+1)*p<=ntok && !memcmp(&tid[i+k*p],&tid[i],p*sizeof(uint64_t))) k++;
        if(k>=K && (bp==0 || k*p>bk*bp)){bp=p;bk=k;}
      }
      if(bp){ uint64_t h=0xabcdef12345ULL+l; for(int j=0;j<bp;j++) h=(h^tid[i+j])*0x100000001B3ULL; tid2[o]=h|((uint64_t)1<<63); tst2[o]=tst[i]; ismac2[o]=1; o++; i+=bp*bk; }
      else { tid2[o]=tid[i]; tst2[o]=tst[i]; ismac2[o]=ismac[i]; o++; i++; }
    }
    memcpy(tid,tid2,o*sizeof(uint64_t)); memcpy(tst,tst2,o*sizeof(long)); memcpy(ismac,ismac2,o); ntok=o;
  }
  for(long c=lo-1;c<=hi;c++) keep[c]=0;
  keep[lo-1]=1; keep[hi]=1; long mc=0; nmacro=0;
  for(long t=0;t<ntok;t++){ if(tst[t]>lo) keep[tst[t]-1]=1; if(ismac[t]){ nmacro++; long e=(t+1<ntok?tst[t+1]:hi+1); mc+=e-tst[t]; } }
  covered=(double)mc/m; ntokfinal=ntok;
}
int main(int argc,char**argv){
  const char*M=argv[1]; long long T=atoll(argv[2]); int side=argc>3?atoi(argv[3]):0; if(argc>4)P=atoi(argv[4]); if(argc>5)K=atoi(argv[5]); if(argc>6)LEV=atoi(argv[6]); long MARG=argc>7?atol(argv[7]):0;
  int ns=(strlen(M)+1)/7; int wr[8][2],dr[8][2],nx[8][2];
  for(int s=0;s<ns;s++)for(int r=0;r<2;r++){const char*x=M+7*s+3*r; wr[s][r]=x[0]-'0'; dr[s][r]=x[1]=='R'?1:-1; nx[s][r]=(x[2]=='-'||x[2]=='Z')?-1:x[2]-'A';}
  static int emax[1<<20]; long epochs=0; double covsum=0, covlast=0; long toklast=0, maclast=0;
  for(int pass=0;pass<2;pass++){
    memset(tape,0,sizeof tape); memset(hsh,0,sizeof hsh); memset(cnt,0,sizeof cnt); memset(keep,1,sizeof keep);
    long long p=W/2,lo=p,hi=p,mn=p,mx=p; int st=0,sawL=0,curmax=0,lastend=0; long ep=0; long long elo=p,ehi=p;
    for(long long k=0;k<T;k++){
      int r=tape[p]; if(nx[st][r]<0){ printf("%s HALT %lld\n",M,k+1); return 0;}
      tape[p]=wr[st][r]; int d=dr[st][r]; int q=nx[st][r];
      long long b=d>0?p:p-1;
      if(keep[b] || b<elo-1 || b>=ehi){ hsh[b]=hsh[b]*1000003ULL+(uint64_t)(q*2+(d>0))+1; if(cnt[b]<65535)cnt[b]++; if(cnt[b]>curmax && b>lo+MARG && b<hi-MARG)curmax=cnt[b]; }
      p+=d; st=q;
      if(p<1||p>=W-1){ printf("%s TAPE\n",M); return 0;}
      if(p<mn)mn=p; if(p>mx)mx=p;
      if(p<lo){lo=p; if(side==1 && mx>lo+20)sawL=1;}
      if(p>hi){hi=p; if(side==0 && mn<hi-20)sawL=1;}
      if(side==2){ if(p<=lo+20 && lastend!=1){ if(lastend) sawL=1; lastend=1;} else if(p>=hi-20 && lastend!=2){ if(lastend) sawL=1; lastend=2;} }
      if(sawL){
        mn=mx=p;
        if(pass==0){ if(ep<(1<<20)) emax[ep]=curmax; }
        else { long half=epochs/2; for(long long c=lo-1;c<=hi;c++){ if(cnt[c] && c>lo+MARG && c<hi-MARG){ if(ep<half){ if(ins(set1,hsh[c]))n1++; } else if(ep<epochs){ if(ins(set2,hsh[c])){n2++; if(!has(set1,hsh[c]))nnew++;} } } } }
        for(long long c=lo-1;c<=hi;c++){hsh[c]=0;cnt[c]=0;}
        ep++; sawL=0; curmax=0;
        tokenize(lo,hi); elo=lo; ehi=hi; if(pass==0){covsum+=covered; covlast=covered; toklast=ntokfinal; maclast=nmacro;}
      }
    }
    if(pass==0) epochs=ep;
  }
  int m1=0,m4=0; for(long e=0;e<epochs&&e<(1<<20);e++){ if(emax[e]>m1)m1=emax[e]; if(e>=epochs*3/4&&emax[e]>m4)m4=emax[e]; }
  printf("side=%d %s epochs=%ld maxX=%d maxX_lastq=%d distinct1=%ld distinct2=%ld new2=%ld cover_last=%.2f tokens_last=%ld macros_last=%ld\n",side,M,epochs,m1,m4,n1,n2,nnew,covlast,toklast,maclast);
  return 0;
}
