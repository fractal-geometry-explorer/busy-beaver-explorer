
// Reachable share from the start state in the standard Busy Beaver model: each of the 2N transitions targets
// a uniform state, or the halt state with probability 1/(N+1) (it then has no outgoing edge).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
int main(int argc,char**argv){ long N=atol(argv[1]),S=atol(argv[2]); rs=atol(argv[3])*5+3;
  int32_t *nx=malloc(8*N),*q=malloc(4*N); uint8_t *seen=malloc(N);
  for(long s=0;s<S;s++){ for(long i=0;i<2*N;i++){ uint64_t r=below(N+1); nx[i]= r==(uint64_t)N?-1:(int32_t)r; }
    memset(seen,0,N); long h=0,t=0; q[t++]=0; seen[0]=1; long allun=1, nh=0;
    while(h<t){ long u=q[h++]; for(int b=0;b<2;b++){ int32_t v=nx[2*u+b]; if(v<0){allun=0;continue;} if(!seen[v]){seen[v]=1;q[t++]=v;} } }
    for(long i=0;i<2*N;i++) if(nx[i]<0) nh++;
    printf("%.6f %d %ld\n",(double)t/N,(int)allun,nh); }
}