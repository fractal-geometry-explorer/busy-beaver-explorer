/* gdip: the two-way hunt with a per-round log of the smallest odd part met (R round bits(n) minbits a)
   and NEWMIN lines on stderr.  Two-way hunt on the reduced stack model of 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB.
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

typedef struct { mpz_t z; long a, k; } Frame;   /* z = x+4; next y index k */
static Frame *st; static long sp = 0, cap = 0;
static mpz_t n, v, t;
static long round_no = 0;           /* rounds completed */
static unsigned long long calls = 0, rcalls = 0, maxdepth_r = 0;
static char *ck; static double deadline = 0, lastck = 0;
static volatile sig_atomic_t gotterm = 0;
static unsigned long long totcalls = 0; static long maxround = 0;
static FILE *logf = NULL;
static int in_round = 0;            /* 1 if stack/v are live */
static int pending = 0;
static unsigned long rmin=~0UL; static long rmina=0;            /* 1: need to call G(t) next */

static void push(void){ if(sp==cap){ long c=cap?cap*2:1024; st=realloc(st,c*sizeof(Frame)); for(long i=cap;i<c;i++) mpz_init(st[i].z); cap=c;} sp++; }
static double now(void){ struct timespec ts; clock_gettime(CLOCK_REALTIME,&ts); return ts.tv_sec+ts.tv_nsec*1e-9; }
static void onterm(int s){ (void)s; gotterm=1; }

static void wr(FILE*f,mpz_t x){ if(!mpz_out_raw(f,x)){perror("w");exit(2);} }
static void rd(FILE*f,mpz_t x){ if(!mpz_inp_raw(x,f)){fprintf(stderr,"bad ckpt\n");exit(2);} }

static char localdir[4096];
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
  if(in_round && bytes >= (size_t)64<<20) writestate(localdir,1);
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
    if(round_no==r0 && in_round && mpz_cmp(n,n0)==0 && totcalls==tc){ fprintf(stderr,"resumed mid-round from local state (depth %ld)\n",sp); mpz_clear(n0); return 1; }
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
  mpz_fdiv_q_2exp(v,f->z,a);           /* v = u */
  { unsigned long bb=mpz_sizeinbase(v,2); if(bb<rmin){rmin=bb;rmina=a; if(rcalls>1000000){fprintf(logf,"# NEWMIN round %ld u_bits %lu a %ld depth %ld calls %llu\n",round_no+1,bb,a,sp,rcalls);} } if(bb<=40) fprintf(stdout,"S %ld %lu %ld\n",round_no+1,mpz_get_ui(v),a); }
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
  { char*j=getenv("LR_JOB"); snprintf(localdir,sizeof localdir,"/var/tmp/ghunt-local-%s",j?j:"test"); char cmd[4200]; snprintf(cmd,sizeof cmd,"mkdir -p '%s'",localdir); if(system(cmd)){} }
  char*dl=getenv("LR_DEADLINE"); if(dl) deadline=atof(dl);
  signal(SIGTERM,onterm);
  mpz_inits(n,v,t,NULL);
  char lq[4096],lp[4096]; snprintf(lq,sizeof lq,"%s/rounds.txt",ck); snprintf(lp,sizeof lp,"%s/rounds.txt.tmp",ck);
  if(!load()){ mpz_set_ui(n,5); round_no=0; in_round=0; FILE*x=fopen(lq,"w"); fprintf(x,"# round bits(n) calls maxdepth minbits(odd part) a_at_min  (n -> G(n) from n=5)\n"); fclose(x); }
  { FILE*a=fopen(lq,"rb"),*b=fopen(lp,"wb"); char buf[1<<16]; size_t m; if(a){ while((m=fread(buf,1,sizeof buf,a))>0) fwrite(buf,1,m,b); fclose(a);} logf=b; }
  lastck=now();
  /* round loop */
  for(;;){
    if(!in_round){
      if(round_no>=target){ checkpoint(); printf("target reached; n mod 2^64 = %lu, bits %lu\n",mpz_getlimbn(n,0),(unsigned long)mpz_sizeinbase(n,2)); return 0; }
      mpz_set(t,n); rcalls=0; maxdepth_r=0; in_round=1; pending=1; sp=0;
    }
    /* run the machine of frames */
    for(;;){
      if(pending){ pending=0; if(!call()) continue; }
      /* v holds a returned value: give it to the top frame */
      if(sp==0) break;
      Frame*f=&st[sp-1];
      if(f->k<0){ /* frame finished: v is its result; pop */ sp--; continue; }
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
    fprintf(logf,"%ld %lu %llu %llu %lu %ld\n",round_no,(unsigned long)mpz_sizeinbase(n,2),rcalls,maxdepth_r,rmin,rmina);
    fprintf(stdout,"R %ld %lu %lu %ld\n",round_no,(unsigned long)mpz_sizeinbase(v,2),rmin,rmina); rmin=~0UL;
    if(gotterm || now()-lastck>240){ checkpoint(); if(gotterm) return 3; }
  }
}
