// twin_window MACHINE S0 S1 K SEED: run S0 steps from blank, then K copies with one random cell of the visited span
// flipped, S1 steps each; reports D-reads of a 1 outside the windows 0 0 D>1 / 1 0 0 0 D>1 1 (F05 twin windows).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
// usage: tw MACHINE S0 S1 K seed  -> runs blank S0 steps, then K perturbed copies (one random bit flip in the used span) for S1 steps
static int W[6][2],D[6][2],N[6][2];
#define TS (1<<24)
static uint8_t base[TS],t[TS];
static long violA,violB;
static int classify(uint8_t*tp,long p){ // 1: 0 0 D>1 ; 2: 1 0 0 0 D>1 1 ; 0 other
  if(tp[p-2]==0&&tp[p-1]==0){ if(tp[p-4]==1&&tp[p-3]==0&&tp[p+1]==1) return 3; return 1;} return 0; }
// returns: 0 ok, 1 halt, 2 violation ; *wcount counts window types
static int run(uint8_t*tp,long *pp,int *sp,long n,long cnt[4],long *lo,long *hi,long *when){
  long p=*pp; int s=*sp;
  for(long i=0;i<n;i++){
    int c=tp[p];
    if(s==3&&c==1){ int k=classify(tp,p); cnt[k]++; if(k==0){*pp=p;*sp=s;*when=i;return 2;} }
    if(W[s][c]<0){*pp=p;*sp=s;*when=i;return 1;}
    tp[p]=W[s][c]; p+=D[s][c]; s=N[s][c];
    if(p<*lo)*lo=p; if(p>*hi)*hi=p;
    if(p<8||p>TS-8){ *when=i; return 3; }
  }
  *pp=p;*sp=s;return 0;
}
int main(int argc,char**argv){
  const char*m=argv[1]; long S0=atol(argv[2]),S1=atol(argv[3]); int K=atoi(argv[4]); srand(atoi(argv[5]));
  for(int q=0;q<6;q++)for(int c=0;c<2;c++){const char*x=m+q*7+c*3; if(x[0]=='-')W[q][c]=-1; else {W[q][c]=x[0]-'0';D[q][c]=x[1]=='R'?1:-1;N[q][c]=x[2]-'A';}}
  long p=TS/2,lo=p,hi=p,when; int s=0; long cnt[4]={0};
  int r=run(base,&p,&s,S0,cnt,&lo,&hi,&when);
  printf("base r=%d span %ld windows other=%ld 00=%ld 1000..1=%ld\n",r,hi-lo,cnt[0],cnt[1],cnt[3]);
  if(r) return 0;
  long res[4]={0}; double wsum=0; long late=0; long ev=0, evok=0;
  for(int k=0;k<K;k++){
    memcpy(t,base,TS); long q=p; int st=s; long l2=lo,h2=hi; long c2[4]={0};
    long f=lo+ (rand()%(hi-lo+1)); t[f]^=1;
    int rr=run(t,&q,&st,S1,c2,&l2,&h2,&when);
    res[rr]++; ev+=c2[0]+c2[1]+c2[3]; evok+=c2[1]+c2[3]; if(rr==2||rr==1){ wsum+=when; if(when>1000000) late++; }
    if(getenv("V")&&(rr==2||rr==1)) printf("pert %d flip@%ld (head %ld) -> %s at step %ld\n",k,f-p,0L,rr==1?"HALT":"VIOL",when);
  }
  printf("summary ok=%ld halt=%ld viol=%ld edge=%ld late(>1e6)=%ld D1events=%ld inwindow=%ld\n",res[0],res[1],res[2],res[3],late,ev,evok);
}
