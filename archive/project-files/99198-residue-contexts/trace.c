#include "/home/user/bbe/tools/c/tm.h"
/* trace STATE maxlines b0 b1 ... : tape 1^b0 0 1^b1 ..., head on last cell. print tape at each visit of lo in state E reading 0 (left-end round) and at right end visits */
static void pr(tm_tape*t,long long k,const char*tag){ printf("%s %lld:",tag,k); long long p=t->lo; while(p<=t->hi){
  /* group 110 */ long long n=0; while(p+2<=t->hi && tm_get(t,p)==1&&tm_get(t,p+1)==1&&tm_get(t,p+2)==0){n++;p+=3;}
  if(n){printf(" (110)^%lld",n);continue;}
  int v=tm_get(t,p); long long r=p; while(r<=t->hi&&tm_get(t,r)==v) r++; 
  if(v) printf(" 1^%lld",r-p); else printf(" 0^%lld",r-p); p=r; }
  printf("\n");}
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m); int S=argv[1][0]-'A'; long long L=atoll(argv[2]);
  tm_tape t; tm_tape_init(&t,1<<22); long long p=0;
  for(int i=3;i<argc;i++){ long long b=atoll(argv[i]); for(long long j=0;j<b;j++){ t.c[p+t.off]=1; p++; } if(i<argc-1){ p++; } }
  t.lo=0; t.hi=p-1; t.head=p-1; int st=S; long long k=0, lines=0; int away=0;
  while(lines<L){ k++; if(!tm_step(&m,&t,&st)){ printf("HALT %lld\n",k); return 0;}
    if(t.head<t.hi-2) away=1;
    if(st==4 && t.head==t.lo && tm_get(&t,t.head)==0){ pr(&t,k,"L"); lines++; }
    if(away && st==S && t.head==t.hi && tm_get(&t,t.head)==1){ pr(&t,k,"R"); lines++; away=0;}
  } return 0; }
