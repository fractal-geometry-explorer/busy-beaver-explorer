/* Exact list of restarts of the pass map between LO and HI whose chain since the last odd-p state has at most B bits.
   usage: restarts LO HI B PART PARTS   (gcc -O2 -o restarts restarts.c)
   e.g. restarts 100 2270368501379637400 24 0 1  (about a second); B = 36 took under 10 minutes on 4 cores.
   'RESTART' means that a run of the map started 3,000 cells earlier reaches it, 'not visited' that it does not.
   A chain starts at a state with p odd at N = n0 (then T = n0) and follows chosen valuations (r,j).  Its T is
   (n*n0 + be)/2^s.  A restart needs T = 2^r (2q-5) with q small, so n0 = (2^(s+r)(2q-5) - be)/n exactly. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef __int128 L; typedef unsigned __int128 U;
static int v2(L n){ uint64_t a=(uint64_t)n; if(a) return __builtin_ctzll(a); return 64+__builtin_ctzll((uint64_t)(n>>64)); }
static L LO,HI; static int B,PART,PARTS; static long chains,tests,sols,cons,found; static int R[80],J[80];
static L rd(char*s){ L n=0; while(*s) n=n*10+*s++-'0'; return n; }
static void pr(L n){ char b[50]; int i=49; b[i]=0; if(!n)b[--i]='0'; while(n){b[--i]='0'+(int)(n%10);n/=10;} printf("%s",b+i); }
static int nx(L*N,L*q){ L p=*N-2-*q; if(p<=0) return 2; int j=v2(p); if(*q-j<-1) return 1; L T=(p>>j)+*q-j+2; int r=v2(T); *N+=2+r; *q=((T>>r)+5)/2; return 0; }
static void leaf(uint64_t n,L be,int s,L c,int bits,int d){ chains++;
  for(int q=3;q+2+bits<=B+5&&q<=60;q++){ int w=2*q-5;
    L t=(L)w<<s; int r=0; while((t-be)/(L)n<LO&&r<70){t<<=1;r++;}
    for(;;r++,t<<=1){ L m=t-be; tests++; if((uint64_t)(m>>64)==0){ if((uint64_t)m%n) goto big; } else if(m%n) goto big;
      { L n0=m/(L)n; if(n0>HI) break; L N=n0+c+2+r; if((N-2-q)&(((L)1<<(q+2))-1)) goto big; sols++;
        /* does the chain really happen from n0? */
        L M=n0+2+v2(n0),Q=((n0>>v2(n0))+5)/2; int ok=(d==0)?v2(n0)==r:v2(n0)==R[0];
        for(int i=1;i<=d&&ok;i++){ L p=M-2-Q; if(p<=0||v2(p)!=J[i]||Q-J[i]<-1){ok=0;break;} L T=(p>>J[i])+Q-J[i]+2; int rr=v2(T); if(i<d&&rr!=R[i]) ok=0; M+=2+rr; Q=((T>>rr)+5)/2; }
        if(ok&&M==N&&Q==q){ cons++;
          /* is n0 visited, with p odd, by the merged run? */
          L A=n0-3000,a=A/3; int hit=0; while(A<=N){ if(A==N&&a==q){hit=1;break;} L A0=A,a0=a; int e=nx(&A,&a); if(e){A=A0+1;a=A/3;} }
          L p=N-2-q; int j=v2(p); int md=(int)((((L)1<<((j-q-1)&1))*((p>>j)%3)+1)%3);
          printf("%s N=",hit?"RESTART":"not visited"); pr(N); printf(" q=%d j=%d buffer mod 3 = %d bits %d steps %d\n",q,j,md,bits,d); if(hit)found++; fflush(stdout); } }
      big: if(t/(L)n>HI) break; } } }
static void rec(uint64_t n,L be,int s,L c,int bits,int d){
  leaf(n,be,s,c,bits,d);
  for(int r=0;bits+r+1+2<=B;r++){ int s1=s+r+1; if(s1>62) break; if((n>>1)>=(1ull<<(s1-1))) continue;
    /* q=(n N+b1)/2^s1, p = N+c1-q, T'=(p + 2^j q)/2^j - j+2 */
    L b1=be+((L)5<<(s1-1)); L c1=c+r; /* N'=n0+c+2+r ; p=N'-2-q */
    for(int j=1;bits+r+1+j+1<=B;j++){ if(d==1&&((r*7+j*3+R[0]*5+J[1])%PARTS)!=PART) continue;
      R[d]=r; J[d+1]=j; uint64_t n2=(1ull<<s1)-n+(n<<j); L b2=(c1<<s1)-b1+(b1<<j)+((L)(2-j)<<(s1+j));
      rec(n2,b2,s1+j,c+2+r,bits+r+j+2,d+1); } } }
int main(int c,char**v){ LO=rd(v[1]);HI=rd(v[2]);B=atoi(v[3]);PART=atoi(v[4]);PARTS=atoi(v[5]); rec(1,0,0,0,0,0); fprintf(stderr,"part %d: chains %ld tests %ld integer solutions %ld real chains %ld visited %ld\n",PART,chains,tests,sols,cons,found); }
