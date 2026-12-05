#include "../../../tools/c/tm.h"
/* returns MACHINE STEPS STATE SIDE [EVERY]
 *
 * The tape at each return of the head to one end: every time the head, in STATE, stands on the SIDE (L or R) end of
 * the visited cells, print
 *     step lo hi maxhead ; pos:ones.zeros ...
 * where the tape from its first 1 is cut into items "a run of 1s and the run of 0s after it", and only the first
 * item and the items other than 1^8 00 (the background word) are listed; the last item, at the end of the visited
 * cells, has zeros = -1.  maxhead: how far the head went from that end since the previous return.  For SIDE R the
 * tape is mirrored (cell p printed as -p), so that both machines of the mirror pair
 *     1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB  (STATE A, SIDE L)
 *     1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF  (STATE C, SIDE R)
 * print configurations of the first machine.  Read by py/particles.py.
 */
int main(int argc,char**argv){
 if(argc<5){fprintf(stderr,"usage: returns MACHINE STEPS STATE L|R [EVERY]\n");return 2;}
 tm_machine m;if(tm_parse(argv[1],&m)){fprintf(stderr,"bad machine\n");return 2;}
 long long max=(long long)atof(argv[2]);int S=argv[3][0]-'A';int R=argv[4][0]=='R';long long E=argc>5?atoll(argv[5]):1;
 tm_tape t;tm_tape_init(&t,1<<16);int st=0;long long k=0,mh=-(1LL<<60),n=0;
 while(k<max){k++;if(!tm_step(&m,&t,&st)){printf("HALT %lld\n",k);return 0;}
  long long hp=R?-t.head:t.head; if(hp>mh)mh=hp;
  if(st==S&&t.head==(R?t.hi:t.lo)){ if(n++%E==0){
    long long lo=R?-t.hi:t.lo, hi=R?-t.lo:t.hi;
    #define G(q) tm_get(&t,R?-(q):(q))
    printf("%lld %lld %lld %lld ;",k,lo,hi,mh);
    long long p=lo; while(p<=hi&&!G(p))p++;
    int first=1;
    while(p<=hi){long long a=p;while(p<=hi&&G(p))p++;long long o=p-a;long long b=p;while(p<=hi+1&&!G(p))p++;long long z=p-b;if(p>hi)z=-1;
      if(first||o!=8||z!=2)printf(" %lld:%lld.%lld",a,o,z);
      first=0;}
    printf("\n");}
   mh=hp;}
 }
 printf("END %lld\n",k);return 0;}
