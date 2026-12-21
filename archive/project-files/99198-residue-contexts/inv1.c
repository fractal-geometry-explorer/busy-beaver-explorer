#include "/home/user/bbe/tools/c/tm.h"
/* sample configs every S steps; check: on the left of the head (excluding the run touching head), any 1-run length = 2 mod 3? same for right side; histogram by state */
long long badL[6],badR[6],tot[6];
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m); long long N=atoll(argv[1]),S=atoll(argv[2]);
 tm_tape t; tm_tape_init(&t,1<<24); int st=0; 
 for(long long k=0;k<N;k++){
  if(k%S==0){ tot[st]++;
    long long p=t.head-1; while(p>=t.lo && tm_get(&t,p)==1) p--; /* skip run touching head (on left) */
    int bl=0; while(p>=t.lo){ if(tm_get(&t,p)==1){ long long c=0; while(p>=t.lo&&tm_get(&t,p)==1){c++;p--;} if(c%3==2) bl=1; } else p--; }
    p=t.head+1; while(p<=t.hi && tm_get(&t,p)==1) p++;
    int br=0; while(p<=t.hi){ if(tm_get(&t,p)==1){ long long c=0; while(p<=t.hi&&tm_get(&t,p)==1){c++;p++;} if(c%3==2) br=1; } else p++; }
    badL[st]+=bl; badR[st]+=br; }
  if(!tm_step(&m,&t,&st)){printf("HALT\n");return 0;} }
 for(int s=0;s<6;s++) printf("%c tot %lld left-has-2mod3 %lld right-has-2mod3 %lld\n",'A'+s,tot[s],badL[s],badR[s]);
}
