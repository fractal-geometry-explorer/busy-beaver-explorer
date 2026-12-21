/* Two-way hunt on the reduced stack model of 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB.
   Rounds: n -> G(n), starting at n = 5 (P(5) after 51 steps).
   G(x) = (3x+7)/2 for odd x; G(2) = 10;
   even x >= 4, x+4 = u*2^a (u odd): u == 1 -> HALT, u == 5 -> LOOP (provably infinite),
   else y_k = u*2^(a-k) - 4 (k = 0..a), v = G(y_bottom), then v = y_k + G(1+v) for k = a-1 .. 0.
   Explicit stack; checkpoints in $LR_CKPT (longrun contract). */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <signal.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/statvfs.h>

typedef struct { mpz_t z; long a, k; } Frame;   /* z = x+4; next y index k */
static Frame *st; static long sp = 0, cap = 0;
static mpz_t n, v, t;
static long round_no = 0;
static unsigned long minodd = ~0UL; static int partial = 0;  /* smallest odd part of x+4 (bits) met in this round; partial: round resumed mid-way */           /* rounds completed */
static unsigned long long calls = 0, rcalls = 0, maxdepth_r = 0;
static char *ck; static double deadline = 0, lastck = 0;
static volatile sig_atomic_t gotterm = 0;
static unsigned long long totcalls = 0; static long maxround = 0;
static FILE *logf = NULL;
static int in_round = 0;            /* 1 if stack/v are live */
static int pending = 0;            /* 1: need to call G(t) next */

static void push(void){ if(sp==cap){ long c=cap?cap*2:1024; st=realloc(st,c*sizeof(Frame)); for(long i=cap;i<c;i++) mpz_init(st[i].z); cap=c;} sp++; }
static double now(void){ struct timespec ts; clock_gettime(CLOCK_REALTIME,&ts); return ts.tv_sec+ts.tv_nsec*1e-9; }
static void onterm(int s){ (void)s; gotterm=1; }

static void wr(FILE*f,mpz_t x){ if(!mpz_out_raw(f,x)){perror("w");exit(2);} }
static void rd(FILE*f,mpz_t x){ if(!mpz_inp_raw(x,f)){fprintf(stderr,"bad ckpt\n");exit(2);} }

static char localdir[4096]; static double lastlocal = 0;
static void writestate(const char*dir,int full){
  char p[4096],q[4096];
  snprintf(p,sizeof p,"%s/state.bin.tmp",dir); snprintf(q,sizeof q,"%s/state.bin",dir);
  FILE*f=fopen(p,"wb"); if(!f){perror("ck");exit(2);}
  if(full){
    fprintf(f,"GH1 %ld %d %d %llu %llu %llu %ld %ld\n",round_no,in_round,pending,totcalls,rcalls,maxdepth_r,sp,maxround);
    wr(f,n); wr(f,v); wr(f,t);
    for(long i=0;i<sp;i++){ fprintf(f,"%ld %ld\n",st[i].a,st[i].k); wr(f,st[i].z); }
  } else { /* the start of the current round: n is still the round's start value */
    fprintf(f,"GH1 %ld %d %d %llu %llu %llu %ld %ld\n",round_no,0,0,totcalls,0ULL,0ULL,0L,maxround);
    wr(f,n); wr(f,n); wr(f,n);
  }
  fflush(f); fsync(fileno(f)); fclose(f); rename(p,q);
}
static void checkpoint(void){
  /* Published state: the full stack if small, else only the start of the round (a resume on another machine
     replays the round).  The full state always goes to a local directory too, used on resume when it matches. */
  size_t bytes=0; for(long i=0;i<sp;i++) bytes+=mpz_size(st[i].z)*8;
  writestate(ck, bytes < (size_t)64<<20);
  /* Big local state: write at most every 15 min, and delete the old copy first so the disk never holds two
     (a crash in between only costs a replay of the round from its published start). */
  /* never on SIGTERM: a slow write of a swapped-out stack can be SIGKILLed half way (lost the round once) */
  /* and never within 30 min of the chunk deadline: a 28GB write from swap started at 15:33 Dec 13 was SIGKILLed
     at the deadline after the old copy had been unlinked, which cost round 71772 its 11.7M calls */
  static double deadline = -1; if(deadline < 0){ char*d=getenv("LR_DEADLINE"); deadline = d ? atof(d) : 0; }
  /* the no-save window scales with the state size (600s + 25MB/s), and one last save is forced in the 10 min before
     that window opens, so a chunk loses about 20 min of a deep round instead of up to 45 (Dec 18) */
  double guard = 600 + (double)bytes/25e6;
  int late = deadline > 0 && now() > deadline - guard;
  int lastchance = deadline > 0 && now() > deadline - guard - 600 && lastlocal < deadline - guard - 600;
  if(in_round && bytes >= (size_t)64<<20 && !gotterm && !late && (now()-lastlocal > 900 || lastchance)){
    double t0 = now();
    char q[4096]; snprintf(q,sizeof q,"%s/state.bin",localdir);
    struct stat sb; unsigned long long old = stat(q,&sb)==0 ? (unsigned long long)sb.st_size : 0;
    struct statvfs vf; unsigned long long fr = statvfs(localdir,&vf)==0 ? (unsigned long long)vf.f_bavail*vf.f_frsize : 0;
    unsigned long long need = bytes + bytes/8 + ((unsigned long long)2<<30);
    if(fr > need) writestate(localdir,1);               /* keep the old copy until the new one is renamed over it */
    /* the file is the state size; after the unlink only 256MB of slack is needed (35GB states hit the 12.5%+2GB margin, Dec 20) */
    else if(fr + old > bytes + ((unsigned long long)1<<28)){ unlink(q); writestate(localdir,1); }
    else fprintf(stderr,"local state skipped: %llu bytes needed, %llu free\n",(unsigned long long)bytes,fr+old);
    lastlocal=now(); fprintf(stderr,"local save: %llu bytes in %.0f s\n",(unsigned long long)bytes,lastlocal-t0); }
  if(logf){ fflush(logf); fsync(fileno(logf)); fclose(logf);
    char lp[4096],lq[4096]; snprintf(lp,sizeof lp,"%s/rounds.txt.tmp",ck); snprintf(lq,sizeof lq,"%s/rounds.txt",ck);
    /* copy-then-rename keeps rounds.txt whole */
    rename(lp,lq); /* tmp already has full content */
    /* reopen: copy lq -> lp for further appends */
    FILE*a=fopen(lq,"rb"),*b=fopen(lp,"wb"); char buf[1<<16]; size_t m;
    while((m=fread(buf,1,sizeof buf,a))>0) fwrite(buf,1,m,b); fclose(a); logf=b; }
  char pp[4096],pq[4096]; snprintf(pp,sizeof pp,"%s/PROGRESS.tmp",ck); snprintf(pq,sizeof pq,"%s/PROGRESS",ck);
  FILE*g=fopen(pp,"w"); fprintf(g,"round %ld done, n %lu bits; in round: depth %ld, calls %llu; total calls %llu\n",
    round_no,(unsigned long)mpz_sizeinbase(n,2),sp,rcalls,totcalls); fclose(g); rename(pp,pq);
  lastck=now();
}
static int load1(const char*dir){
  char q[4096]; snprintf(q,sizeof q,"%s/state.bin",dir); FILE*f=fopen(q,"rb"); if(!f) return 0;
  long nsp; if(fscanf(f,"GH1 %ld %d %d %llu %llu %llu %ld %ld",&round_no,&in_round,&pending,&totcalls,&rcalls,&maxdepth_r,&nsp,&maxround)!=8){fprintf(stderr,"bad hdr\n");exit(2);}
  fgetc(f); rd(f,n); rd(f,v); rd(f,t);
  sp=0; for(long i=0;i<nsp;i++){ push(); if(fscanf(f,"%ld %ld",&st[i].a,&st[i].k)!=2) exit(2); fgetc(f); rd(f,st[i].z); }
  fclose(f); return 1;
}
static int load(void){
  if(!load1(ck)) return 0;
  if(in_round) return 1;
  long r0=round_no; unsigned long long tc=totcalls; mpz_t n0; mpz_init_set(n0,n);
  if(load1(localdir)){
    if(round_no==r0 && in_round && mpz_cmp(n,n0)==0 && totcalls==tc){ fprintf(stderr,"resumed mid-round from local state (depth %ld)\n",sp); partial=1; mpz_clear(n0); return 1; }
    fprintf(stderr,"local state does not match; replaying round %ld\n",r0+1);
  }
  round_no=r0; totcalls=tc; mpz_set(n,n0); in_round=0; pending=0; sp=0; rcalls=0; maxdepth_r=0; mpz_clear(n0);
  return 1;
}
static void done(const char*what){
  fprintf(logf,"END %s in round %ld (depth %ld, round calls %llu)\n",what,round_no+1,sp,rcalls);
  checkpoint();
  char p[4096],q[4096]; snprintf(p,sizeof p,"%s/RESULT.tmp",ck); snprintf(q,sizeof q,"%s/RESULT",ck);
  FILE*f=fopen(p,"w"); fprintf(f,"%s in round %ld\n",what,round_no+1); if(!strcmp(what,"HALT")||!strcmp(what,"LOOP")){ fprintf(f,"argument x = "); mpz_out_str(f,10,t); fprintf(f,"\n"); } fclose(f); rename(p,q);
  printf("%s in round %ld\n",what,round_no+1); exit(0);
}

/* call G(t): either returns immediately (sets v, returns 1) or pushes a frame (returns 0). */
static int call(void){
  calls++; rcalls++;
  if(mpz_odd_p(t)){ mpz_fdiv_q_2exp(v,t,1); mpz_add(v,v,t); mpz_add_ui(v,v,4); return 1; } /* (3t+7)/2 = t + (t>>1) + 4 for odd t */
  if(mpz_cmp_ui(t,2)==0){ mpz_set_ui(v,10); return 1; }
  push(); Frame*f=&st[sp-1];
  mpz_add_ui(f->z,t,4); long a=mpz_scan1(f->z,0); f->a=a;
  { unsigned long ob=(unsigned long)mpz_sizeinbase(f->z,2)-(unsigned long)a; if(ob<minodd) minodd=ob; }
  mpz_fdiv_q_2exp(v,f->z,a);           /* v = u */
  if(mpz_cmp_ui(v,1)==0) done("HALT");
  if(mpz_cmp_ui(v,5)==0) done("LOOP");
  if(mpz_cmp_ui(v,3)==0){ mpz_set_ui(v,10); f->k=a-2; }
  else { mpz_sub_ui(v,v,4); mpz_mul_ui(v,v,3); mpz_add_ui(v,v,7); mpz_fdiv_q_2exp(v,v,1); f->k=a-1; }
  if((unsigned long long)sp>maxdepth_r) maxdepth_r=sp;
  return 0;
}

int main(int argc,char**argv){
  long target = argc>1 ? atol(argv[1]) : 1000000;
  ck=getenv("LR_CKPT"); if(!ck) ck=".";
  { char*j=getenv("LR_JOB"); snprintf(localdir,sizeof localdir,"/var/tmp/ghunt-local-%s",j?j:"test"); char cmd[4200]; snprintf(cmd,sizeof cmd,"mkdir -p '%s'; rm -f '%s/state.bin.tmp'",localdir,localdir); if(system(cmd)){} }
  char*dl=getenv("LR_DEADLINE"); if(dl) deadline=atof(dl);
  signal(SIGTERM,onterm);
  mpz_inits(n,v,t,NULL);
  char lq[4096],lp[4096]; snprintf(lq,sizeof lq,"%s/rounds.txt",ck); snprintf(lp,sizeof lp,"%s/rounds.txt.tmp",ck);
  if(!load()){ mpz_set_ui(n,5); round_no=0; in_round=0; FILE*x=fopen(lq,"w"); fprintf(x,"# round bits(n) calls maxdepth [minodd]  (n -> G(n) from n=5; from round 44231 a 5th column: fewest bits of the odd part of x+4 over the even arguments x of the round, * if the round was resumed mid-way so the minimum covers only the part after the resume)\n"); fclose(x); }
  { FILE*a=fopen(lq,"rb"),*b=fopen(lp,"wb"); char buf[1<<16]; size_t m; if(a){ while((m=fread(buf,1,sizeof buf,a))>0) fwrite(buf,1,m,b); fclose(a);} logf=b; }
  lastck=now();
  /* round loop */
  for(;;){
    if(!in_round){
      if(round_no>=target){ checkpoint(); printf("target reached; n mod 2^64 = %lu, bits %lu\n",mpz_getlimbn(n,0),(unsigned long)mpz_sizeinbase(n,2)); return 0; }
      mpz_set(t,n); rcalls=0; maxdepth_r=0; in_round=1; pending=1; sp=0; minodd=~0UL; partial=0;
    }
    /* run the machine of frames */
    for(;;){
      if(pending){ pending=0; if(!call()) continue; }
      /* v holds a returned value: give it to the top frame */
      if(sp==0) break;
      Frame*f=&st[sp-1];
      if(f->k<0){ /* frame finished: v is its result; pop (and give its memory back) */ mpz_realloc2(f->z,64); sp--; continue; }
      /* v is the value at level k+1 (initially the bottom); if a G(1+v) result is pending, combine */
      /* Encoding: f->k >= 0 and phase bit in sign of a: a>=0 means need to call G(1+v); a<0 means v = G(1+v_old), add y_k */
      if(f->a>=0){ mpz_add_ui(t,v,1); f->a = -f->a-1; pending=1; }
      else { long a=-f->a-1; /* v = y_k + v */
        mpz_fdiv_q_2exp(t,f->z,f->k); mpz_sub_ui(t,t,4); mpz_add(v,v,t); f->k--; f->a=a; }
      if((calls & 0xFFFF)==0){ double tn=now(); if(gotterm || tn-lastck>240){
          checkpoint(); if(gotterm) return 3; } }
    }
    /* round complete: n = v */
    mpz_set(n,v); round_no++; in_round=0; totcalls+=rcalls;
    if(round_no>=44231) fprintf(logf,"%ld %lu %llu %llu %lu%s\n",round_no,(unsigned long)mpz_sizeinbase(n,2),rcalls,maxdepth_r,minodd==~0UL?0UL:minodd,partial?"*":"");
    else fprintf(logf,"%ld %lu %llu %llu\n",round_no,(unsigned long)mpz_sizeinbase(n,2),rcalls,maxdepth_r);
    if(gotterm || now()-lastck>240){ checkpoint(); if(gotterm) return 3; }
  }
}
