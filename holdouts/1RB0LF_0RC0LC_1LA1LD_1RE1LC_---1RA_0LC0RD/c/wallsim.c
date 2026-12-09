/* Fast passes of the wall model of 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD (see py/model.py, lean/Pass.lean).
   Reads states from stdin, one per line:  MAXPASSES lam K lit_K n_K ... lit_1 n_1 n0 steps
   (lit = wall literal string, n = counts, steps = decimal).  Runs passes of the rule tables while they apply
   (the conditions of Pass.lean's mpass) and at most MAXPASSES; prints the state in the same form, preceded by the
   number of passes done and the deepest wall index reached.  Exact: the same arithmetic as pass_spec. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static const char *WALLS[10]={"01011","01111","0101101","11","01","1111","0101","011111","1","011"};
static const int ISTr[10]={1,0,0,1,0,1,0,0,0,0};
static const int NEED[10]={0,1,0,1,0,1,0,0,1,1};
static const int DOUT[10]={0,1,0,1,0,1,0,1,1,1};
static const int LUP[10]={0,0,1,0,0,0,0,0,0,0};
static const int STR[10]={0,32,18,0,18,0,18,30,30,26};
static const int STT[10]={5,0,0,9,0,11,0,0,0,0};
static const int STX[10]={22,0,0,30,0,34,0,0,0,0};
#define MAXK 4096
static int s[MAXK]; static long long n[MAXK]; static char *lit[MAXK]; static long long r[MAXK];
static char lam[256];
static int widx(const char *x){ for(int i=0;i<10;i++) if(!strcmp(x,WALLS[i])) return i; return -1; }
static void pr128(u128 v){ char b[64]; int i=63; b[i]=0; if(!v){putchar('0');return;} while(v){b[--i]='0'+(int)(v%10); v/=10;} fputs(b+i,stdout); }
static u128 rd128(const char *x){ u128 v=0; while(*x) v=v*10+(*x++-'0'); return v; }
int main(void){
  char buf[1<<16]; static char tok[64];
  long long maxp; int K;
  while(scanf("%lld %255s %d",&maxp,lam,&K)==3){
    for(int k=K;k>=1;k--){ char *L=malloc(4096); if(scanf("%4095s %lld",L,&n[k])!=2) return 1; lit[k]=L; s[k]=widx(L); }
    scanf("%lld %63s",&n[0],tok); u128 t=rd128(tok);
    long long done=0; int maxdepth=0;
    while(done<maxp){
      /* check the pass applies */
      int k=1, ok=1;
      for(;;){
        if(k>K){ if(strcmp(lam,"1101")&&strcmp(lam,"111101111")) ok=0; break; }
        int st=s[k]; if(st<0){ok=0;break;}
        if(ISTr[st]){ if(n[k]<NEED[st]+1){ok=0;break;} k++; continue; }
        if(n[k]<NEED[st]) ok=0;
        break;
      }
      if(!ok) break;
      /* do it */
      u128 S=10+(u128)7*n[0];
      r[1]=n[0]+1; k=1;
      for(;;){
        if(k>K){
          int d; int c;
          if(!strcmp(lam,"1101")){ strcpy(lam,"111111"); d=0; c=18; } else { strcpy(lam,"1101"); d=1; c=32; }
          n[k-1]=r[k]-1+d; S+=c+(u128)13*(r[k]-1); break;
        }
        int st=s[k];
        if(!ISTr[st]){
          n[k]=n[k]-NEED[st]+LUP[st];
          n[k-1]=r[k]-1+DOUT[st];
          S+=STR[st]+(u128)13*(r[k]-1);
          s[k]=(st+1)%10; lit[k]=(char*)WALLS[s[k]]; break;
        }
        long long a=n[k]-NEED[st];
        S+=(u128)7*a+STT[st]; r[k+1]=a; k++;
      }
      if(k>maxdepth) maxdepth=k;
      for(int j=k-1;j>=1;j--){
        int st=s[j];
        n[j]=n[j]+1;                       /* n[j] was set as the right run of wall j+1's event */
        n[j-1]=DOUT[st]+r[j]-1;
        S+=STX[st]+(u128)13*(r[j]-1);
        s[j]=(st+1)%10; lit[j]=(char*)WALLS[s[j]];
      }
      t+=S; done++;
    }
    printf("%lld %d %s %d",done,maxdepth,lam,K);
    for(int k=K;k>=1;k--) printf(" %s %lld",lit[k],n[k]);
    printf(" %lld ",n[0]); pr128(t); putchar('\n'); fflush(stdout);
  }
  return 0;
}
