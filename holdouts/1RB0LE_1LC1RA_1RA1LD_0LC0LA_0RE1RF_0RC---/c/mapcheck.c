// Cross-check DeepMind's map (README clause table, step counts) against a direct simulation of the machine.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
// machine 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---  states A..F = 0..5
static const int W[6][2]={{1,0},{1,1},{1,1},{0,0},{0,1},{0,-1}}, Mv[6][2]={{1,-1},{-1,1},{1,-1},{-1,-1},{1,1},{1,0}}, Nx[6][2]={{1,4},{2,0},{0,3},{2,0},{4,5},{2,-1}};
#define T (1<<24)
static unsigned char tape[T];
int main(int argc,char**argv){
  ll maxt=atoll(argv[1]); ll pos=T/2,lo=pos,hi=pos; int st=0; ll t=0;
  ll m=0,k=0,b=2; ll mt=2; long checks=0;
  for(;;){
    while(t<mt){ int r=tape[pos]; if(Nx[st][r]<0){printf("machine halted at %lld (map said %lld)\n",t,mt);return 1;}
      tape[pos]=W[st][r]; int ns=Nx[st][r]; pos+=Mv[st][r]; st=ns; t++; if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(pos<1||pos>=T-1){printf("tape\n");return 1;} }
    // check C(m,k,b)
    if(st!=2){printf("state mismatch at t=%lld\n",t);return 1;}
    ll p=pos; for(ll i=0;i<b;i++) if(tape[p+i]!=1){printf("right block bad t=%lld\n",t);return 1;}
    for(ll i=p+b;i<=hi+1;i++) if(tape[i]){printf("right zeros bad t=%lld\n",t);return 1;}
    ll q=p-1; for(ll i=0;i<k;i++){ if(tape[q]!=0||tape[q-1]!=1){printf("stretch bad t=%lld\n",t);return 1;} q-=2; }
    for(ll i=0;i<m;i++){ if(tape[q]!=1){printf("left block bad t=%lld m=%lld k=%lld b=%lld\n",t,m,k,b);return 1;} q--; }
    for(ll i=q;i>=lo-1;i--) if(tape[i]){printf("left zeros bad t=%lld\n",t);return 1;}
    checks++;
    if(t>maxt) break;
    // one map step
    if(m>=3&&b>=1){ mt+=6*k+9; m-=3;k+=2;b-=1; }
    else if(b==0){ mt+=4*k+3; m+=1; b=2*k+2; k=0; }
    else if(m==0){ if(b==1){mt+=4*k+7; m=2*k+3;k=0;b=2;} else {mt+=4*k+8; m=2*k+2;k=1;b-=2;} }
    else if(m==1){ if(k==0){mt+=4; m=0;b+=2;} else if(b==1){mt+=4*(k-1)+37; m=2*(k-1)+7;k=0;b=2;} else {mt+=4*(k-1)+38; m=2*(k-1)+6;k=1;b-=2;} }
    else { if(k==0){ if(b==1){mt+=8;m=0;k=1;b=0;} else {printf("map halts\n");return 0;} }
      else if(k==1){mt+=10;m=0;} else if(b==1){mt+=4*(k-2)+25;m=2*(k-2)+7;k=0;b=2;} else {mt+=4*(k-2)+26;m=2*(k-2)+6;k=1;b-=2;} }
  }
  printf("OK: %ld map states matched the machine tape exactly, up to step %lld (cells %lld)\n",checks,t,hi-lo+1);
}
