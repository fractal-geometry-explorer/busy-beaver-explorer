// Entry-level shapes at long turns of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC.
// usage: shapes STEPS MINSPAN  -> lines "step state shape"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char t[N];
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
static char out[1<<22];
static int match(int p,int hi,const char*w){int n=strlen(w);if(p+n>hi+1)return 0;for(int i=0;i<n;i++)if(t[p+i]!=w[i]-'0')return 0;return 1;}
static char cls(long n){ return n==0?'0': (n==1?'1': (n&1?'o':'e')); }
// emit token stream: entries D(m)=1110(110)^m, B(m)=0001(001)^m, loose a^m / c^m, literal bits; head marker
static int o;
static char last[64]; static int lastrep;
static void emit_item(const char*s){
  if(strcmp(s,last)==0){ if(!lastrep){ out[o++]='+'; lastrep=1;} return; }
  strcpy(last,s); lastrep=0; o+=sprintf(out+o," %s",s);
}
static void seg(int p,int hi){
  char buf[64];
  while(p<=hi){
    if(match(p,hi,"1110")){ int q=p+4; long m=0; while(match(q,hi,"110")){q+=3;m++;} sprintf(buf,"d%c",cls(m)); emit_item(buf); p=q; continue;}
    if(match(p,hi,"0001")){ int q=p+4; long m=0; while(match(q,hi,"001")){q+=3;m++;} sprintf(buf,"b%c",cls(m)); emit_item(buf); p=q; continue;}
    if(match(p,hi,"001")){ int q=p; long m=0; while(match(q,hi,"001")){q+=3;m++;} sprintf(buf,"a%c",cls(m)); emit_item(buf); p=q; continue;}
    if(match(p,hi,"110")){ int q=p; long m=0; while(match(q,hi,"110")){q+=3;m++;} sprintf(buf,"c%c",cls(m)); emit_item(buf); p=q; continue;}
    sprintf(buf,"%d",t[p]); emit_item(buf); last[0]=0; p++;
  }
}
static void shape(int lo,int hi,int h,int st){
  o=0; last[0]=0; lastrep=0; char buf[16];
  if(lo<h) seg(lo,h-1);
  sprintf(buf,"[%c]",'A'+st); emit_item(buf); last[0]=0;
  if(h<=hi) seg(h,hi);
  out[o]=0;
}
int main(int argc,char**argv){
  long long T=atoll(argv[1]); int minspan=atoi(argv[2]);
  int h=N/2,s=0,lo=h,hi=h,lastd=0,segh=h;
  for(long long i=0;i<T;i++){
    int r=t[h]; if(S[s][r]<0){printf("HALT %lld\n",i);return 0;}
    int d=M[s][r];
    if(d!=lastd){ int span=abs(h-segh); int thr=(hi-lo)/6; if(thr<minspan)thr=minspan;
      if(lastd && span>=thr){ int a=lo,b=hi; if(a>h)a=h; if(b<h)b=h; while(a<b&&!t[a])a++; while(b>a&&!t[b])b--; shape(a,b,h,s); printf("%lld %d%s\n",i,span,out);} segh=h; lastd=d; }
    t[h]=W[s][r]; h+=d; s=S[s][r]; if(h<lo)lo=h; if(h>hi)hi=h;
  }
}
