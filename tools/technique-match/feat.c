// Behavioural features of a 6-state 2-symbol TM from a blank tape.
// usage: feat MACHINE  -> one JSON line. Checkpoints at 1e6, 1e7, 1e8 steps; the last one also lists the
// 12-cell windows of the tape with their counts (g12).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#define NS 6
static int W[NS][2], MV[NS][2], NX[NS][2];
static long long T[3]={1000000LL,10000000LL,100000000LL};
#define HALF 100000100LL
static uint8_t *tape,*seen; // seen: visited in the last tenth of the run
int main(int c,char**v){
  const char*s=v[1]; int hs=-1,hb=-1;
  for(int q=0;q<NS;q++)for(int b=0;b<2;b++){const char*t=s+q*7+b*3;
    if(t[0]=='-'){NX[q][b]=-1;hs=q;hb=b;} else {W[q][b]=t[0]-'0';MV[q][b]=t[1]=='R'?1:-1;NX[q][b]=t[2]-'A';}}
  tape=calloc(2*HALF,1); seen=calloc(2*HALF,1);
  long long pos=HALF,lo=HALF,hi=HALF; int q=0,dir=0; long long step=0,runstart=0;
  printf("{\"m\":\"%s\",\"hs\":%d,\"hb\":%d,\"cp\":[",s,hs,hb);
  int halted=0;
  for(int k=0;k<3;k++){
    long long t0=step, tend=T[k], tmark=tend-tend/10;
    long long tr[NS][2]; memset(tr,0,sizeof tr);
    long long turns=0, sw[4]={0,0,0,0}, dec[10]; memset(dec,0,sizeof dec);
    long long turnEdgeL=0,turnEdgeR=0; long long ones_changed=0;
    long long cnt=0; int marked=0;
    uint8_t *snap=NULL; long long slo=0,shi=0;
    while(step<tend){
      if(!marked && step>=tmark){marked=1; memset(seen+lo,0,hi-lo+1); slo=lo;shi=hi; snap=malloc(hi-lo+1); memcpy(snap,tape+lo,hi-lo+1);}
      int b=tape[pos]; if(NX[q][b]<0){halted=1;break;}
      tr[q][b]++;
      int d=MV[q][b];
      if(d!=dir){ // a turn: classify the finished run
        long long len=step-runstart, w=hi-lo+1;
        if(len<8)sw[0]+=len; else if(len<64)sw[1]+=len; else if(len*4<w)sw[2]+=len; else sw[3]+=len;
        turns++; if(pos-lo<=8)turnEdgeL++; if(hi-pos<=8)turnEdgeR++;
        runstart=step; dir=d;
      }
      tape[pos]=W[q][b]; seen[pos]=1;
      if((cnt&1023)==0){ long long w=hi-lo+1; int z=(int)((pos-lo)*10/w); if(z>9)z=9; dec[z]++; }
      cnt++;
      q=NX[q][b]; pos+=d; if(pos<lo)lo=pos; if(pos>hi)hi=pos; step++;
    }
    long long w=hi-lo+1, ones=0, fresh=0, changed=0, rle=0, maxrun1=0,maxrun0=0,run=0;
    for(long long i=lo;i<=hi;i++){ ones+=tape[i]; fresh+=seen[i];
      if(i==lo||tape[i]!=tape[i-1]){rle++;run=1;}else run++;
      if(tape[i]){if(run>maxrun1)maxrun1=run;}else if(i>lo&&i<hi){if(run>maxrun0)maxrun0=run;} }
    if(snap){for(long long i=slo;i<=shi;i++)changed+=snap[i-slo]!=tape[i]; free(snap);}
    // k-gram stats (k=8 and 12) over the written region
    static int g8[256]; static int g12[4096]; memset(g8,0,sizeof g8); memset(g12,0,sizeof g12);
    unsigned x=0; long long n8=0,n12=0;
    for(long long i=lo;i<=hi;i++){ x=((x<<1)|tape[i]); if(i-lo>=7){g8[x&255]++;n8++;} if(i-lo>=11){g12[x&4095]++;n12++;} }
    int d8=0,d12=0; double h8=0,h12=0;
    for(int i=0;i<256;i++)if(g8[i]){d8++;double p=(double)g8[i]/n8;h8-=p*log2(p);}
    for(int i=0;i<4096;i++)if(g12[i]){d12++;double p=(double)g12[i]/n12;h12-=p*log2(p);}
    // best short period: fraction of i with tape[i]==tape[i+p]
    double bestper=0; int bestp=0;
    for(int p=1;p<=24;p++){ long long m=0,n=0; for(long long i=lo;i+p<=hi;i++){n++; m+=tape[i]==tape[i+p];} double f=n?(double)m/n:0; if(f>bestper+1e-9){bestper=f;bestp=p;} }
    // LZ78 phrase count
    long long lz=0; { int cap=1<<22; int (*ch)[2]=malloc(sizeof(int[2])*cap); int nn=1; ch[0][0]=ch[0][1]=0; int cur=0;
      for(long long i=lo;i<=hi;i++){int b=tape[i]; if(ch[cur][b]){cur=ch[cur][b];} else { if(nn<cap){ch[nn][0]=ch[nn][1]=0;ch[cur][b]=nn++;} lz++; cur=0; } } free(ch); }
    // halves: ones density and rle on each half around the origin
    long long onesL=0,onesR=0,rleL=0,rleR=0; for(long long i=lo;i<=hi;i++){ if(i<HALF){onesL+=tape[i]; if(i>lo&&tape[i]!=tape[i-1])rleL++;} else {onesR+=tape[i]; if(i>HALF&&tape[i]!=tape[i-1])rleR++;} }
    printf("%s{\"T\":%lld,\"step\":%lld,\"halted\":%d,\"L\":%lld,\"R\":%lld,\"pos\":%lld,\"ones\":%lld,\"onesL\":%lld,\"onesR\":%lld,\"rle\":%lld,\"rleL\":%lld,\"rleR\":%lld,\"max1\":%lld,\"max0\":%lld,\"fresh\":%lld,\"changed\":%lld,\"turns\":%lld,\"teL\":%lld,\"teR\":%lld,\"sw\":[%lld,%lld,%lld,%lld],\"d8\":%d,\"h8\":%.4f,\"d12\":%d,\"h12\":%.4f,\"per\":%d,\"perf\":%.4f,\"lz\":%lld,\"n\":%lld,\"q\":%d,",
      k?",":"",tend,step,halted,HALF-lo,hi-HALF,pos-HALF,ones,onesL,onesR,rle,rleL,rleR,maxrun1,maxrun0,fresh,changed,turns,turnEdgeL,turnEdgeR,sw[0],sw[1],sw[2],sw[3],d8,h8,d12,h12,bestp,bestper,lz,step-t0,q);
    printf("\"tr\":["); for(int a=0;a<NS;a++)for(int b=0;b<2;b++)printf("%s%lld",a+b?",":"",tr[a][b]);
    printf("],\"dec\":["); for(int i=0;i<10;i++)printf("%s%lld",i?",":"",dec[i]); printf("]");
    if(k==2){ printf(",\"g12\":["); int first=1; for(int i=0;i<4096;i++)if(g12[i]){printf("%s[%d,%d]",first?"":",",i,g12[i]);first=0;} printf("]"); }
    printf("}");
    if(halted)break;
  }
  printf("]}\n"); return 0;
}
