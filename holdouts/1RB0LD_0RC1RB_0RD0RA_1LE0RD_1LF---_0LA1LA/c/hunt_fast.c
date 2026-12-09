/* Fast halt hunt for 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA (BMO problem 8), branchless round map.
 * Same round map and checkpoint format as hunt.c (state "n x c", near.txt "round x c d"), so it resumes hunt.c's runs.
 * Internally uses S = x + c and d = c - 2x + 2 (so x = (S - d + 2)/3):
 *   d >= 2 (c >= 2x)            : S += 5, d = 3d - 2S - 8            [(x,c) -> (3x+3, c-2x+2)]
 *   d <  0, d even (c = 2h)     : S += 3, d = 3d/2 + S + 8           [(x,c) -> (x-h-2, 3h+5)]
 *   d <  0, d odd  (c = 2h+1)   : S += 5, d = (3d+17)/2 + S          [(x,c) -> (x-h-2, 3h+8)]
 *   d in {0, 1}                 : halt (c = 2x-2 or 2x-1)
 * (S on the right is the old S.)  Rounds with -2 <= d <= 3 are logged to near.txt.
 * usage: hunt_fast TARGET_ROUNDS            (longrun checkpoint contract; $LR_CKPT)
 *        hunt_fast --bench ROUNDS X C       (run from (X,C), print final n x c, no files)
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
  int nn=0; for(size_t i=0;i<nearlen;i++) if(nearbuf[i]=='\n') nn++;
  l=snprintf(s,sizeof s,"round %.6g x=%lld c=%lld S=%lld nearlog=%d\n",(double)n,x,c,x+c,nn-1); wfile("PROGRESS",s,l);
}
/* run until n reaches stop or something rare happens (|d| small); returns with n,S,d updated */
static inline i64 block(i64 *pS,i64 *pd,i64 cnt){
  i64 S=*pS,d=*pd,i;
  for(i=0;i<cnt;i++){
    if((u64)(d+2)<6) break;            /* near or halt: handled by caller */
    i64 t=3*d, q=2*S;
    i64 dn=(t+q+17)>>1;               /* = floor((3d+17)/2) + S: 3d/2+8+S for even d, (3d+17)/2+S for odd d */
    i64 up=t-q-8;
    i64 sn=S+3+2*(d&1), su=S+5;
    /* branchless select: d < 0 ? (dn, sn) : (up, su) */
    __asm__("test %[d],%[d]\n\tcmovs %[dn],%[up]\n\tcmovs %[sn],%[su]"
            : [up]"+r"(up), [su]"+r"(su) : [d]"r"(d), [dn]"r"(dn), [sn]"r"(sn) : "cc");
    d=up; S=su;
  }
  *pS=S;*pd=d; return i;
}
int main(int argc,char**argv){
  i64 target; int bench=0;
  if(argc>=5&&!strcmp(argv[1],"--bench")){ bench=1; target=(i64)atof(argv[2]); x=atoll(argv[3]); c=atoll(argv[4]); dir[0]=0; }
  else {
    target=(i64)atof(argv[1]); const char*e=getenv("LR_CKPT"); strcpy(dir,e?e:".");
    char p[4200]; snprintf(p,sizeof p,"%s/state",dir); FILE*f=fopen(p,"r");
    if(f){ if(fscanf(f,"%lld %lld %lld",&n,&x,&c)!=3){fprintf(stderr,"bad state\n");return 2;} fclose(f);
      snprintf(p,sizeof p,"%s/near.txt",dir); f=fopen(p,"r"); if(f){nearlen=fread(nearbuf,1,sizeof nearbuf-1,f);fclose(f);} }
    else { nearlen=snprintf(nearbuf,sizeof nearbuf,"# round x c d (d=c-2x+2; halt iff d in {0,1})\n"); }
  }
  fprintf(stderr,"start n=%lld x=%lld c=%lld\n",n,x,c);
  i64 S=x+c,d=c-2*x+2; time_t last=time(0); struct timespec t0,t1; clock_gettime(CLOCK_MONOTONIC,&t0); i64 n0=n;
  for(;;){
    i64 stop=n+200000000; if(stop>target) stop=target;
    while(n<stop){
      i64 k=block(&S,&d,stop-n); n+=k;
      if(n>=stop) break;
      /* rare: -2 <= d <= 3 */
      x=(S-d+2)/3; c=S-x;
      if(!bench && nearlen<sizeof nearbuf-200) nearlen+=snprintf(nearbuf+nearlen,sizeof nearbuf-nearlen,"%lld %lld %lld %lld\n",n,x,c,d);
      if(bench) fprintf(stderr,"near %lld %lld %lld %lld\n",n,x,c,d);
      if(d==0||d==1){
        if((x==3&&c==4)||(x==2&&c==3)){ fprintf(stderr,"special state at round %lld\n",n); if(!bench)ckpt(); return 2; }
        n++; char p[256];
        snprintf(p,sizeof p,"HALT at round %lld x=%lld c=%lld\n",n,x,c);
        if(!bench){ ckpt(); wfile("HALT",p,strlen(p)); ckpt(); }
        printf("%s",p); return 0;
      }
      /* one ordinary step */
      i64 t=3*d; if(d<0){ i64 dn=((t+16+(d&1))>>1)+S; S+=3+2*(d&1); d=dn; } else { i64 up=t-2*S-8; S+=5; d=up; }
      n++;
    }
    x=(S-d+2)/3; c=S-x;
    if((S-d+2)%3!=0||x<0||c<0||S>(i64)1e17){ fprintf(stderr,"invariant/overflow guard n=%lld S=%lld d=%lld\n",n,S,d); if(!bench)ckpt(); return 2; }
    time_t now=time(0);
    if(bench){ if(n>=target){ clock_gettime(CLOCK_MONOTONIC,&t1); double dt=(t1.tv_sec-t0.tv_sec)+1e-9*(t1.tv_nsec-t0.tv_nsec);
        printf("%lld %lld %lld\n",n,x,c); fprintf(stderr,"%.3g rounds/s\n",(n-n0)/dt); return 0; } continue; }
    if(now-last>=240||n>=target){ ckpt(); last=now; }
    if(n>=target){ ckpt(); printf("done %lld rounds x=%lld c=%lld\n",n,x,c); return 0; }
  }
}
