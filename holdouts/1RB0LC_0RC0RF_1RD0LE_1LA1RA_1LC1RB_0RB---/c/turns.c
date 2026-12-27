// usage: turns LIMIT START  : distinct turns (stretches not covered by rule copies), first time and count
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct{int st,off,len;const char*pat;int k;const char*name;} Rule;
static Rule R[]={
#include "rules.inc"
};
static int T[12][3]={
#include "tab.inc"
};
#define NR (sizeof R/sizeof R[0])
#define W 200
typedef struct{int st0,h0,len,st1,h1,k;unsigned char w0[2*W],w1[2*W];uint64_t first,cnt;} Turn;
static Turn tu[4096]; static int nt=0;
int main(int c,char**v){
  uint64_t limit=strtoull(v[1],0,10); int st=v[2][0]-'A';
  size_t N=(size_t)1<<31; unsigned char*tape=calloc(2*N,1); size_t pos=N; uint64_t t=0;
  int in=0; size_t lo=0,hi=0,p0=0; uint64_t t0=0; int st0=0; unsigned char snap[2*W+1]; size_t base=0;
  uint64_t cov[32]={0}; uint64_t next=1000000;
  while(t<limit){
    int hit=-1;
    for(unsigned i=0;i<NR;i++) if(R[i].st==st){ int ok=1; const char*p=R[i].pat; unsigned char*q=tape+pos+R[i].off;
      for(int j=0;j<R[i].len;j++) if(q[j]!=p[j]-'0'){ok=0;break;} if(ok){hit=i;break;} }
    if(hit>=0||0){
      if(in){ // close
        int len=hi-lo+1,h0=p0-lo,h1=(int)((long)pos-(long)lo); int f=-1;
        for(int i=0;i<nt;i++) if(tu[i].st0==st0&&tu[i].h0==h0&&tu[i].len==len&&!memcmp(tu[i].w0,snap+(lo-base),len)){f=i;break;}
        if(f<0){ if(nt==4096){puts("too many");return 1;} f=nt++; tu[f].st0=st0;tu[f].h0=h0;tu[f].len=len;memcpy(tu[f].w0,snap+(lo-base),len);memcpy(tu[f].w1,tape+lo,len);tu[f].st1=st;tu[f].h1=h1;tu[f].k=t-t0;tu[f].first=t0;tu[f].cnt=0; }
        else if(tu[f].st1!=st||tu[f].h1!=h1||memcmp(tu[f].w1,tape+lo,len)){puts("INCONSISTENT");return 1;}
        tu[f].cnt++; in=0;
      }
      cov[hit]+=R[hit].k;
      for(int j=0;j<R[hit].k;j++){int*x=T[2*st+tape[pos]]; tape[pos]=x[0]; pos+=x[1]; st=x[2]; t++;}
    } else {
      if(!in){in=1;st0=st;p0=pos;t0=t;lo=hi=pos;base=pos-W;memcpy(snap,tape+base,2*W+1);}
      int*x=T[2*st+tape[pos]]; if(x[2]<0){printf("HALT at step %llu\n",(unsigned long long)t+1);break;}
      tape[pos]=x[0]; pos+=x[1]; st=x[2]; t++;
      if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(hi-base>=2*W||lo<=base){puts("turn too wide");return 1;}
    }
    if(t>=next){fprintf(stderr,"%llu %d\n",(unsigned long long)t,nt);next*=10;}
  }
  uint64_t tot=0; for(unsigned i=0;i<NR;i++)tot+=cov[i];
  printf("steps %llu covered %llu (%.4f%%) turns %d\n",(unsigned long long)t,(unsigned long long)tot,100.0*tot/t,nt);
  for(unsigned i=0;i<NR;i++) printf("rule %-20s %llu\n",R[i].name,(unsigned long long)cov[i]);
  for(int i=0;i<nt;i++){ printf("turn %d first %llu count %llu steps %d : ",i,(unsigned long long)tu[i].first,(unsigned long long)tu[i].cnt,tu[i].k);
    for(int j=0;j<tu[i].len;j++){ if(j==tu[i].h0)printf(" %c> ",'A'+tu[i].st0); putchar('0'+tu[i].w0[j]); }
    printf(" -> ");
    if(tu[i].h1<0) printf("%c> | ",'A'+tu[i].st1);
    for(int j=0;j<tu[i].len;j++){ if(j==tu[i].h1)printf(" %c> ",'A'+tu[i].st1); putchar('0'+tu[i].w1[j]); }
    if(tu[i].h1>=tu[i].len) printf(" | %c>",'A'+tu[i].st1);
    puts(""); }
}
