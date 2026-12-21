// ovstart MACHINE PRELEN A1 A2 ...: for each A (ascending), print the last config before A with state C, head on "11",
// and everything from lo+PRELEN to head-1 made of 1010 blocks (the overflowing increment's start). "A step head lo tape".
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int argc,char**argv){ tm_machine m; tm_parse(argv[1],&m); int P=atoi(argv[2]); int n=argc-3,j=0;
 tm_tape t; tm_tape_init(&t,1<<22); int st=0; char *best=malloc(1<<20); long long bk=-1,bh=0,blo=0;
 for(long long k=0;j<n;k++){
   long long A=atoll(argv[3+j]);
   if(k==A){ printf("%lld %lld %lld %lld %s\n",A,bk,bh,blo,best); fflush(stdout); j++; bk=-1; continue; }
   if(st==2 && k>A-20000 && tm_get(&t,t.head)==1 && tm_get(&t,t.head+1)==1){
     long long a=t.lo+P, ok=(t.head-a)%4==0 && t.head>a;
     for(long long p=a;ok&&p<t.head;p+=4) ok=tm_get(&t,p)==1&&tm_get(&t,p+1)==0&&tm_get(&t,p+2)==1&&tm_get(&t,p+3)==0;
     if(ok){ bk=k; bh=t.head-t.lo; blo=t.lo; long long q=0; for(long long p=t.lo;p<=t.hi;p++) best[q++]='0'+tm_get(&t,p); best[q]=0; }
   }
   if(!tm_step(&m,&t,&st)){printf("HALT\n");return 0;}
 }
 return 0;}
