/* Halt hunt for 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA (BMO problem 8) on DeepMind's halts-iff map, accelerated
 * to whole rounds.  Round start = P(x, 0, c) = 0^inf 1111 0^x F> 0 1^c 011 0^inf  (DeepMind's notation).
 *   c >= 2x           : (x, c) -> (3x+3, c-2x+2)
 *   c = 2x-2 or 2x-1  : halt (except (3,4) and (2,3), which never occur after round 2)
 *   c <= 2x-3, even   : (x, c) -> (x - c/2 - 2, 3c/2 + 5)
 *   c <= 2x-3, odd    : (x, c) -> (x - (c-1)/2 - 2, 3(c-1)/2 + 8)
 * Checked against DeepMind's `next` by ../dm.py and ../rounds.c.
 * longrun checkpoint contract: state in $LR_CKPT/state (n x c), near events (|d| <= 2, d = c-2x+2) in $LR_CKPT/near.txt.
 * usage: hunt TARGET_ROUNDS
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
typedef long long i64; typedef unsigned long long u64;
static char dir[4096]; static i64 n=0,x=4,c=11; static char nearbuf[1<<20]; static size_t nearlen=0;
static void wfile(const char*name,const char*data,size_t len){
  char p[4200],t[4300]; snprintf(p,sizeof p,"%s/%s",dir,name); snprintf(t,sizeof t,"%s.tmp",p);
  FILE*f=fopen(t,"w"); if(!f){perror(t);exit(2);} fwrite(data,1,len,f); fflush(f); fsync(fileno(f)); fclose(f); rename(t,p);
}
static void ckpt(void){
  char s[256]; int l=snprintf(s,sizeof s,"%lld %lld %lld\n",n,x,c); wfile("near.txt",nearbuf,nearlen); wfile("state",s,l);
  l=snprintf(s,sizeof s,"round %.4g x=%lld c=%lld S=%lld near=%zu\n",(double)n,x,c,x+c,nearlen?(size_t)1:0); wfile("PROGRESS",s,l);
}
int main(int argc,char**argv){
  i64 target=(i64)atof(argv[1]); const char*e=getenv("LR_CKPT"); strcpy(dir,e?e:".");
  char p[4200]; snprintf(p,sizeof p,"%s/state",dir); FILE*f=fopen(p,"r");
  if(f){ if(fscanf(f,"%lld %lld %lld",&n,&x,&c)!=3){fprintf(stderr,"bad state\n");return 2;} fclose(f);
    snprintf(p,sizeof p,"%s/near.txt",dir); f=fopen(p,"r"); if(f){nearlen=fread(nearbuf,1,sizeof nearbuf-1,f);fclose(f);} }
  else { nearlen=snprintf(nearbuf,sizeof nearbuf,"# round x c d (d=c-2x+2; halt iff d in {0,1})\n"); }
  fprintf(stderr,"start n=%lld x=%lld c=%lld\n",n,x,c);
  time_t last=time(0);
  for(;;){
    i64 stop=n+100000000; if(stop>target) stop=target;
    while(n<stop){
      i64 d=c-2*x+2;
      if(d>=-2&&d<=3 && nearlen<sizeof nearbuf-200){ nearlen+=snprintf(nearbuf+nearlen,sizeof nearbuf-nearlen,"%lld %lld %lld %lld\n",n,x,c,d); }
      if(d>=2){ i64 nx=3*x+3; c=d; x=nx; }
      else if(d>=0){
        if((x==3&&c==4)||(x==2&&c==3)){ fprintf(stderr,"special state at round %lld\n",n); ckpt(); return 2; }
        n++; 
        ckpt(); snprintf(p,sizeof p,"HALT at round %lld x=%lld c=%lld\n",n,x,c); wfile("HALT",p,strlen(p)); ckpt(); printf("%s",p); return 0;
      }
      else if(c&1){ i64 h=(c-1)>>1; x=x-h-2; c=3*h+8; }
      else { i64 h=c>>1; x=x-h-2; c=3*h+5; }
      n++;
      if(x>(i64)1e17||c>(i64)1e17){ fprintf(stderr,"overflow guard\n"); ckpt(); return 2; }
    }
    time_t now=time(0); if(now-last>=300||n>=target){ ckpt(); last=now; }
    if(n>=target){ ckpt(); printf("done %lld rounds x=%lld c=%lld\n",n,x,c); return 0; }
  }
}
