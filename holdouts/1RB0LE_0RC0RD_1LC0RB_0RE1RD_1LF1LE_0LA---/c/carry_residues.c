/* carry_residues: the cascade map of cascade.c (same code path), with a histogram of the carries c that run past the
 * end of the list: c mod 3, mod 5, mod 7 and the 2-adic valuation of c.  A residue shield (N3 in the stack-reduction
 * recipe) would show as a residue class that never occurs; the machine halts iff some such carry is a power of 2.
 *
 *   gcc -O2 -o carry_residues carry_residues.c && ./carry_residues MAPSTEPS
 *
 * Result for 10^8 map steps (4 December 2026): 1,703,929 carries past the end; mod 3: 569,549 / 567,364 / 567,016;
 * mod 5 and mod 7 flat to 0.5%; valuations 0, 1, 2, ... occur 852,866, 425,917, 213,010, ... (halving each time).
 * No residue class is missing, so there is no small-modulus shield.
 */
#include <stdio.h>
#include <stdlib.h>
#define K 4096
static long long ns[K]; static int k;
int main(int argc,char**argv){
  long long N=atoll(argv[1]); k=2; ns[0]=1; ns[1]=1;
  long long ends=0, m3[3]={0}, m5[5]={0}, m7[7]={0}, v2h[64]={0}, small=0;
  for(long long it=1;it<=N;it++){
    if(ns[0]==1){ ns[1]+=3; for(int i=0;i+1<k;i++) ns[i]=ns[i+1]; k--; if(k>=2) ns[1]+=1; else ns[k++]=1; }
    else { long long v=ns[0]; int i=0;
      for(;;){ long long h=v/2,c=v-h; ns[i]=h; if(h==0){printf("ZERO %lld\n",it);return 0;}
        if(v&1){ while(k<i+3) ns[k++]=0; ns[i+1]+=c+2; ns[i+2]+=1; break; }
        if(i+1>=k){ ends++; m3[c%3]++; m5[c%5]++; m7[c%7]++; int t=0; long long o=c; while(!(o&1)){o>>=1;t++;} v2h[t]++;
          if(ends<=40) printf("it %lld end carry %lld (k=%d i=%d)\n",it,c,k,i);
          ns[k++]=0; }
        v=ns[i+1]+c; i++; } }
  }
  printf("ends %lld\nmod3:",ends); for(int i=0;i<3;i++) printf(" %lld",m3[i]);
  printf("\nmod5:"); for(int i=0;i<5;i++) printf(" %lld",m5[i]);
  printf("\nmod7:"); for(int i=0;i<7;i++) printf(" %lld",m7[i]);
  printf("\nv2:"); for(int i=0;i<20;i++) printf(" %lld",v2h[i]); printf("\n");
}
