// random ordinary wall configurations: do any of them halt?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char tape[N];
int tr[6][2][3]; // write, dir(+1/-1), next (-1 halt)
void parse(const char*s){ for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=s+q*7+b*3; if(t[2]=='-'){tr[q][b][2]=-1;continue;} tr[q][b][0]=t[0]-'0'; tr[q][b][1]=t[1]=='R'?1:-1; tr[q][b][2]=t[2]-'A';}}
static const char *P[6] = {"1001", "1001100", "100110", "10011", "10010", "0"};
unsigned long long rs=88172645463325252ULL; unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){ setvbuf(stdout,0,_IONBF,0); parse(argv[1]); long trials=atol(argv[2]); int maxg=atoi(argv[3]); long long maxsteps=atoll(argv[4]); int kmax=atoi(argv[5]); int ming=atoi(argv[6]);
 long halts=0;
 for(long t=0;t<trials;t++){
  memset(tape,0,N); int pos=N/2; int start=pos; char desc[4096]; int dl=0;
  int k=1+xr()%kmax;
  int g0=ming+xr()%(maxg-ming+1); for(int i=0;i<g0;i++){tape[pos]=1;pos+=4;} dl+=sprintf(desc+dl,"c^%d",g0);
  for(int w=0;w<k;w++){ int s=xr()%6; const char*p=P[s]; for(int j=0;p[j];j++) tape[pos++]=p[j]-'0'; int g=ming+xr()%(maxg-ming+1); for(int i=0;i<g;i++){tape[pos]=1;pos+=4;} dl+=sprintf(desc+dl," %s c^%d",p,g);}
  {const char*p="1001"; for(int j=0;p[j];j++) tape[pos++]=p[j]-'0';} dl+=sprintf(desc+dl," 1001");
  int h=start, st=3; long long n=0;
  while(n<maxsteps){ int b=tape[h]; if(tr[st][b][2]<0){halts++; printf("HALT after %lld: %s\n",n,desc); break;} tape[h]=tr[st][b][0]; h+=tr[st][b][1]; st=tr[st][b][2]; n++; if(h<1||h>N-2)break;}
 }
 printf("trials %ld halts %ld\n",trials,halts);
}
