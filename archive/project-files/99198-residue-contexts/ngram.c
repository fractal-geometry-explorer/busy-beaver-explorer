#include "/home/user/bbe/tools/c/tm.h"
/* dump n-grams of closed 1-run classes on each side (read inward: far end first, B marks far blank end),
   excluding the run touching the head and the K cells next to the head are NOT excluded (we use full side).
   Output lines: side g1 g2 ... gn  (classes: 1..C exact, C+1+c%3 big) */
#include <string.h>
#define C 6
int cls(long long c){ return c<=C? (int)c : C+1+(int)((c-C-1)%3); }
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m); long long N=atoll(argv[1]),S=atoll(argv[2]); int n=atoi(argv[3]); long long st0=argc>4?atoll(argv[4]):1000;
 tm_tape t; tm_tape_init(&t,1<<24); int st=0; static int seq[1<<22];
 for(long long k=0;k<N;k++){
  if(k%S==0 && k>=st0){
   for(int side=0;side<2;side++){ int dir=side?-1:1; /* inward: start at far end, walk toward head */
     long long far= side? t.hi : t.lo; long long p=far; int len=0; seq[len++]=0; /* 0 = B */
     long long stop = t.head; /* exclusive */
     while(side? p>stop : p<stop){ if(tm_get(&t,p)==0){p+=dir;continue;} long long c=0; long long q=p; while((side?q>stop:q<stop) && tm_get(&t,q)==1){c++;q+=dir;} 
        if(!(side?q>stop:q<stop)) break; /* open run touching head: skip */
        seq[len++]=cls(c); p=q; if(len>=(1<<22)-2) break; }
     for(int i=0;i+n<=len;i++){ printf("%d",side); for(int j=0;j<n;j++) printf(" %d",seq[i+j]); printf("\n"); }
     for(int i=1;i<n && i<=len;i++){ printf("%d",side); for(int j=0;j<i;j++) printf(" %d",seq[len-i+j]); printf(" E\n"); }
   } }
  if(!tm_step(&m,&t,&st)){printf("HALT\n");return 0;} }
}
