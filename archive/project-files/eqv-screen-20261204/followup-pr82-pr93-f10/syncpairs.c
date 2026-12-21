/* Does X pass through h(Y config) (h: 1->11, 0->0), aligned at the left end of the visited region?
   Y run TY steps; every Y config hashed with image head at start or end of its block. X run TX steps; at every X
   step lookup. Prints matched (Ystate, Xstate, head-convention, Y symbol under head) pair counts and coverage. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W (1<<16)
typedef unsigned long long u64;
static const u64 MOD=(1ULL<<61)-1;
static u64 mulm(u64 a,u64 b){__uint128_t r=(__uint128_t)a*b; u64 lo=(u64)(r&MOD), hi=(u64)(r>>61); u64 s=lo+hi; if(s>=MOD)s-=MOD; return s;}
static u64 pw[4*W];
static void parse(const char*M,int wr[8][2],int dr[8][2],int nx[8][2]){int ns=(strlen(M)+1)/7; for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*q=M+7*s+3*y; if(q[2]=='-'){nx[s][y]=-1;}else{wr[s][y]=q[0]-'0';dr[s][y]=q[1]=='R'?1:-1;nx[s][y]=q[2]-'A';}}}
#define HS (1<<24)
static u64 hk[HS]; static int hv[HS];
static void put(u64 k,int v){ if(!k)k=1; u64 i=(k*0x9E3779B97F4A7C15ULL)>>40; while(hk[i]&&hk[i]!=k) i=(i+1)&(HS-1); hk[i]=k; hv[i]=v; }
static int get(u64 k){ if(!k)k=1; u64 i=(k*0x9E3779B97F4A7C15ULL)>>40; while(hk[i]){ if(hk[i]==k) return hv[i]; i=(i+1)&(HS-1);} return -1; }
int main(int c,char**v){ int xw[8][2],xd[8][2],xn[8][2],yw[8][2],yd[8][2],yn[8][2]; parse(v[1],xw,xd,xn); parse(v[2],yw,yd,yn);
  long long TY=atoll(v[3]), TX=atoll(v[4]); pw[0]=1; for(int i=1;i<4*W;i++) pw[i]=mulm(pw[i-1],1000003);
  static unsigned char yt[W], xt[2*W]; long long yh=W/2, ylo=yh, yhi=yh; int yq=0;
  for(long long t=0;t<TY;t++){
    /* hash h(Y) from ylo, record head image positions */
    u64 H=0; long long pos=0, hs=-1, he=-1;
    for(long long p=ylo;p<=yhi+1;p++){ int s=yt[p]; if(p==yh) hs=pos; if(s){ H=(H+pw[pos])%MOD; H=(H+pw[pos+1])%MOD; pos+=2;} else pos+=1; if(p==yh) he=pos-1; }
    int sym=yt[yh];
    u64 k1=(H*31+hs*7+1)%MOD*8+yq, k2=(H*31+he*7+2)%MOD*8+yq;
    put(k1,(int)t*16+0*8+sym); put(k2,(int)t*16+8+sym);
    int n=yn[yq][sym]; if(n<0) break; yt[yh]=yw[yq][sym]; yh+=yd[yq][sym]; yq=n; if(yh<ylo)ylo=yh; if(yh>yhi)yhi=yh;
  }
  long long xh=W, xlo=xh, xhi=xh; int xq=0; u64 Habs=0; /* hash with absolute positions offset (p - 0) */
  static long long cnt[8][8][2][2]; long long matched=0, lastm=0, maxgap=0;
  for(long long t=0;t<TX;t++){
    /* relative hash: sum over cells of pw[p - xlo]; maintain absolute and convert via recompute when xlo changes (rare) */
    u64 Hr=0; /* recompute lazily: cheap enough for small widths */
    for(long long p=xlo;p<=xhi+1;p++) if(xt[p]) Hr=(Hr+pw[p-xlo])%MOD;
    for(int ys=0;ys<6;ys++){ u64 k=(Hr*31+(xh-xlo)*7+1)%MOD*8+ys; int r=get(k); if(r>=0&&(r&8)==0){printf("P %d %lld %c %c s\n",r>>4,t,65+ys,65+xq);cnt[ys][xq][0][r&1]++; matched++; if(t-lastm>maxgap)maxgap=t-lastm; lastm=t;}
      k=(Hr*31+(xh-xlo)*7+2)%MOD*8+ys; r=get(k); if(r>=0&&(r&8)){printf("P %d %lld %c %c e\n",r>>4,t,65+ys,65+xq);cnt[ys][xq][1][r&1]++; matched++; if(t-lastm>maxgap)maxgap=t-lastm; lastm=t;} }
    int sym=xt[xh]; int n=xn[xq][sym]; if(n<0) break; xt[xh]=xw[xq][sym]; xh+=xd[xq][sym]; xq=n; if(xh<xlo)xlo=xh; if(xh>xhi)xhi=xh;
  }
  printf("X steps %lld matched %lld maxgap %lld\n",TX,matched,maxgap);
  for(int a=0;a<6;a++)for(int b=0;b<6;b++)for(int e=0;e<2;e++)for(int s=0;s<2;s++) if(cnt[a][b][e][s]) printf("Y%c X%c %s sym%d : %lld\n",'A'+a,'A'+b,e?"end":"start",s,cnt[a][b][e][s]);
}
