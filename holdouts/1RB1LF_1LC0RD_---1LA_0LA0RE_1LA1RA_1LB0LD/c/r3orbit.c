// r3orbit.c: the round map of 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD iterated by divide and conquer on m mod 3^k.
// Round start (n, T); m = n - 1, c = m mod 3; table (T, c) -> (d, T') or halt; n' = 4 (m - c)/3 + d,
// i.e. 3 m' = 4 m + e with e = 3 (d - 1) - 4 c.  k rounds depend on m mod 3^k only, and 3^k m_k = 4^k m + B_k.
// usage: python3 ../py/gentab.py 60000 (writes tab.txt); gcc -O2 -o r3orbit r3orbit.c -lgmp;
//        LR_CKPT=dir ./r3orbit tab.txt 28 4294967296    (resumable; RESULT, PROGRESS, visits.txt land in dir)
// Checked: n - 1 mod 2^64 and the bit length agree with py/zonemap.py after 2^20 rounds (26 tails, as there).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <gmp.h>
static int NT, NR; static int *Nd, *Nt; // Nd[3*t+c] = d, Nt = next tail; Nt=-1 halt, -2 stuck/unknown
static long long *visits;
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
#define LEAF 48
static mpz_t P3[64], P4[64]; static long Pk[64]; static int nP;
static void pw(long k, mpz_t **p3, mpz_t **p4){
  for(int i=0;i<nP;i++) if(Pk[i]==k){*p3=&P3[i];*p4=&P4[i];return;}
  if(nP>=64){fprintf(stderr,"pow cache\n");exit(3);}
  mpz_init(P3[nP]);mpz_init(P4[nP]);mpz_ui_pow_ui(P3[nP],3,k);mpz_ui_pow_ui(P4[nP],4,k);Pk[nP]=k;
  *p3=&P3[nP];*p4=&P4[nP];nP++;
}
// result: 0 ok (*T updated, B set), 1 halt at relative round *at, 2 unknown tail at *at
static int solve(int *T, const mpz_t x, long k, mpz_t B, long *at){
  if(k<=LEAF){
    mpz_t m,p3; mpz_init_set(m,x); mpz_init_set_ui(p3,1); mpz_set_ui(B,0);
    int t=*T; int r=0;
    for(long j=0;j<k;j++){
      int c=mpz_fdiv_ui(m,3);
      if(t>=NR){r=2;*at=j;break;}
      int nt=Nt[3*t+c];
      if(nt==-1){r=1;*at=j;break;}
      if(nt<0){r=2;*at=j;break;}
      long e=3L*(Nd[3*t+c]-1)-4L*c;
      visits[t]++;
      mpz_mul_2exp(m,m,2); if(e>=0) mpz_add_ui(m,m,e); else mpz_sub_ui(m,m,-e); mpz_divexact_ui(m,m,3);
      mpz_mul_2exp(B,B,2); if(e>=0) mpz_addmul_ui(B,p3,e); else mpz_submul_ui(B,p3,-e); mpz_mul_ui(p3,p3,3);
      t=nt;
    }
    *T=t; mpz_clear(m); mpz_clear(p3); return r;
  }
  long h=k/2; mpz_t *a3,*a4,*b3,*b4; pw(h,&a3,&a4); pw(k-h,&b3,&b4);
  mpz_t x1,B1,B2; mpz_inits(x1,B1,B2,NULL);
  mpz_fdiv_r(x1,x,*a3);
  int r=solve(T,x1,h,B1,at);
  if(r){mpz_clears(x1,B1,B2,NULL);return r;}
  mpz_mul(x1,*a4,x); mpz_add(x1,x1,B1); mpz_divexact(x1,x1,*a3); mpz_fdiv_r(x1,x1,*b3);
  r=solve(T,x1,k-h,B2,at);
  if(r){*at+=h;mpz_clears(x1,B1,B2,NULL);return r;}
  mpz_mul(B,B1,*b4); mpz_addmul(B,B2,*a3);
  mpz_clears(x1,B1,B2,NULL); return 0;
}

// longrun job mode: r3lr TABLE LOG2SEG KT   (state in $LR_CKPT/state.bin; result in $LR_CKPT/RESULT)
// Keeps m_j mod 3^(KT - j) only: the rounds up to KT need nothing more.
#include <unistd.h>
static char ck[4096];
static void path(char*o,const char*n){snprintf(o,4096,"%s/%s",getenv("LR_CKPT")?getenv("LR_CKPT"):".",n);}
static void wfile(const char*name,const char*text){char p[4096],q[4200];path(p,name);snprintf(q,sizeof q,"%s.tmp",p);
  FILE*o=fopen(q,"w");fputs(text,o);fflush(o);fsync(fileno(o));fclose(o);rename(q,p);}
static void save(mpz_t m,int T,long done,long long nvis){char p[4096],q[4200];path(p,"state.bin");snprintf(q,sizeof q,"%s.tmp",p);
  FILE*o=fopen(q,"wb");fprintf(o,"%d %ld %lld\n",T,done,nvis);mpz_out_raw(o,m);
  fwrite(visits,sizeof(long long),NR,o);fflush(o);fsync(fileno(o));fclose(o);rename(q,p);}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); static char line[1<<16];
  if(!fgets(line,sizeof line,f))return 2; NR=atoi(line); NT=NR;
  Nd=malloc(sizeof(int)*3*NR); Nt=malloc(sizeof(int)*3*NR); visits=calloc(NR,sizeof(long long));
  for(int i=0;i<NR;i++){if(!fgets(line,sizeof line,f))return 2; char*p=line;
    for(int c=0;c<3;c++){while(*p==' ')p++;
      if(*p=='H'){Nt[3*i+c]=-1;p++;} else if(*p=='S'){Nt[3*i+c]=-2;p++;}
      else{Nd[3*i+c]=strtol(p,&p,10);p++;Nt[3*i+c]=strtol(p,&p,10);}}}
  int lg=atoi(argv[2]); long K=1L<<lg; long KT=atol(argv[3]);
  mpz_t m,x,B,q; mpz_inits(m,x,B,q,NULL); int T=0; long done=0; long long nv=0;
  char p[4096]; path(p,"RESULT"); if(access(p,F_OK)==0) return 0;
  path(p,"state.bin"); FILE*in=fopen(p,"rb");
  if(in){ if(fscanf(in,"%d %ld %lld",&T,&done,&nv)!=3)return 2; fgetc(in); mpz_inp_raw(m,in);
          if(fread(visits,sizeof(long long),NR,in)!=(size_t)NR)return 2; fclose(in);
          fprintf(stderr,"resumed at round %ld\n",done); }
  else { mpz_set_ui(m,10); mpz_ui_pow_ui(q,3,KT); mpz_fdiv_r(m,m,q); }   // round 1 starts at n = 11
  double t0=now();
  while(done<KT){
    long k=K; if(KT-done<k)k=KT-done;
    mpz_t *k3,*k4; pw(k,&k3,&k4);
    long at; mpz_fdiv_r(x,m,*k3);
    int r=solve(&T,x,k,B,&at);
    if(r){ char txt[512]; snprintf(txt,sizeof txt,"%s at round %ld (round 1 = the round from n = 11, empty tail); tail index %d\n",
             r==1?"HALT":"OUT_OF_TABLE",done+at+1,T); wfile("RESULT",txt); printf("%s",txt); return r==1?0:0; }
    mpz_mul(m,m,*k4); mpz_add(m,m,B); mpz_divexact(m,m,*k3); done+=k;
    mpz_ui_pow_ui(q,3,KT-done); mpz_fdiv_r(m,m,q);           // keep only what rounds up to KT need
    save(m,T,done,0);
    char txt[512]; snprintf(txt,sizeof txt,"round %ld of %ld: no halt, tail %d, state %zu bits, m mod 2^64 %016lx, %.0fs this chunk\n",
      done,KT,T,mpz_sizeinbase(m,2),(unsigned long)mpz_getlimbn(m,0),now()-t0); wfile("PROGRESS",txt);
    printf("%s",txt); fflush(stdout);

  }
  { char txt[512]; long nz=0; for(int i=0;i<NR;i++) if(visits[i]) nz++;
    snprintf(txt,sizeof txt,"NO_HALT through round %ld (round 1 = n = 11, empty tail); %ld distinct tails visited\n",KT,nz);
    wfile("RESULT",txt); printf("%s",txt);
    path(p,"visits.txt"); char q2[4200]; snprintf(q2,sizeof q2,"%s.tmp",p); FILE*o=fopen(q2,"w");
    for(int i=0;i<NR;i++) if(visits[i]) fprintf(o,"%d %lld\n",i,visits[i]); fclose(o); rename(q2,p); }
  return 0;
}
