// How often is every halting transition in a state unreachable from the start state?
// (Such machines provably never halt.)  Three models:
//   one  : exactly one HALT transition, others uniform over 4N options
//   pois : each transition HALT w.p. 1/(4N+1)          (first simulation)
//   bb   : each transition targets one of N states or H (standard Busy Beaver count:
//          4(N+1) options, 4 of which go to H)
// usage: reach N samples seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
int main(int argc,char**argv){
  long N=atol(argv[1]),S=atol(argv[2]); rs=atol(argv[3])*7919+1;
  int32_t *nx=malloc(4*2*N), *q=malloc(4*N); uint8_t *seen=malloc(N);
  const char *name[3]={"one","pois","bb"};
  for(int m=0;m<3;m++){
    long safe=0, nohalt=0;
    for(long s=0;s<S;s++){
      long hpos = m==0 ? (long)below(2*N) : -1; int any=0;
      for(long i=0;i<2*N;i++){
        if(m==0){ nx[i]= i==hpos ? -1 : (int32_t)below(N); }
        else if(m==1){ nx[i]= below(4*N+1)==4*(uint64_t)N ? -1 : (int32_t)below(N); }
        else { uint64_t r=below(N+1); nx[i]= r==(uint64_t)N ? -1 : (int32_t)r; }
        if(nx[i]<0) any=1;
      }
      if(!any){ nohalt++; safe++; continue; }
      memset(seen,0,N); long h=0,t=0; q[t++]=0; seen[0]=1; int reach=0;
      while(h<t && !reach){ long u=q[h++];
        for(int b=0;b<2;b++){ int32_t v=nx[2*u+b]; if(v<0){reach=1;break;}
          if(!seen[v]){seen[v]=1;q[t++]=v;} } }
      if(!reach) safe++;
    }
    printf("%-5s N=%-8ld provably non-halting by reachability: %.4f  (of which no HALT at all: %.4f)\n",
           name[m],N,(double)safe/S,(double)nohalt/S);
  }
}
