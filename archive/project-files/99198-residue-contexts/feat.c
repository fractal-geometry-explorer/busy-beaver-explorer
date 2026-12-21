#include "/home/user/bbe/tools/c/tm.h"
/* sample configs; for each side (outward from head, skipping the run touching the head? no: include all), list 1-run classes and zero-run lengths; print bigram set per side */
#include <string.h>
int cls(long long c){ return c<=6? (int)c : 7+(int)(c%3); }
long long big[2][12][12]; long long zz[2][8];
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m); long long N=atoll(argv[1]),S=atoll(argv[2]);
 tm_tape t; tm_tape_init(&t,1<<24); int st=0;
 for(long long k=0;k<N;k++){
  if(k%S==0 && k>1000){
   for(int side=0;side<2;side++){ int dir=side?1:-1; long long p=t.head+dir; long long lim= side? t.hi: t.lo; int prev=11; 
     /* skip run touching head*/ while((side?p<=lim:p>=lim) && tm_get(&t,p)==1) p+=dir;
     while(side?p<=lim:p>=lim){ long long z=0; while((side?p<=lim:p>=lim)&&tm_get(&t,p)==0){z++;p+=dir;} if(!(side?p<=lim:p>=lim)) break; zz[side][z<7?z:7]++;
        long long c=0; while((side?p<=lim:p>=lim)&&tm_get(&t,p)==1){c++;p+=dir;} int cl=cls(c); big[side][prev][cl]++; prev=cl; } }
  }
  if(!tm_step(&m,&t,&st)){printf("HALT\n");return 0;} }
 for(int side=0;side<2;side++){ printf("%s zero-runs:",side?"RIGHT":"LEFT"); for(int z=0;z<8;z++) printf(" %d:%lld",z,zz[side][z]); printf("\n bigrams (near,far):");
   for(int a=0;a<12;a++) for(int b=0;b<12;b++) if(big[side][a][b]) printf(" %d-%d",a,b); printf("\n"); }
}
