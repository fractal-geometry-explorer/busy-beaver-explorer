// window CTL, C port of wctl2.py.  usage: wctl K LIMIT dfaL dfaR   (dfa files: n, then n lines "a b" with -1 dead)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
const char*M="1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF";
int W[6][2],Mv[6][2],Nx[6][2];
typedef struct{int n; int (*d)[2]; int *pc,*po; int *pre;} DFA; // pre lists: for state q, entries pre[po[q]..po[q+1]) encoded p*2+x
DFA rd(const char*f){DFA A; FILE*F=fopen(f,"r"); fscanf(F,"%d",&A.n); A.d=malloc(sizeof(int[2])*A.n); for(int i=0;i<A.n;i++) fscanf(F,"%d %d",&A.d[i][0],&A.d[i][1]); fclose(F);
  A.po=calloc(A.n+1,sizeof(int)); for(int i=0;i<A.n;i++)for(int x=0;x<2;x++) if(A.d[i][x]>=0) A.po[A.d[i][x]+1]++;
  for(int i=0;i<A.n;i++) A.po[i+1]+=A.po[i]; A.pre=malloc(sizeof(int)*(A.po[A.n]+1)); int*fill=calloc(A.n,sizeof(int));
  for(int i=0;i<A.n;i++)for(int x=0;x<2;x++){int j=A.d[i][x]; if(j>=0) A.pre[A.po[j]+fill[j]++]=i*2+x;} return A;}
int K; uint64_t HS; uint64_t *H; uint64_t *Q; uint64_t *PAR; long qn=0,qh=0;
#define ENC(s,L,R,lt,rt) (((uint64_t)(s))|((uint64_t)(L)<<3)|((uint64_t)(R)<<(3+K))|((uint64_t)(lt)<<(3+2*K))|((uint64_t)(rt)<<(3+2*K+LB)))
int LB; long LIMIT;
long find(uint64_t v){uint64_t h=(v*0x9E3779B97F4A7C15ull)>>20; h&=HS-1; while(H[h]){ if(H[h]==v+1) return -1; h=(h+1)&(HS-1);} return h;}
int add(uint64_t v,uint64_t par){long h=find(v); if(h<0) return 0; H[h]=v+1; Q[qn]=v; PAR[qn]=par; qn++; if(qn>=LIMIT){printf("LIMIT\n"); exit(0);} return 1;}
void show(uint64_t v){int s=v&7; unsigned L=(v>>3)&((1u<<K)-1), R=(v>>(3+K))&((1u<<K)-1); long lt=(v>>(3+2*K))&((1ull<<LB)-1), rt=v>>(3+2*K+LB);
  printf("%c {%ld}",'A'+s,lt); for(int i=K-1;i>=0;i--) printf("%d",(L>>i)&1); printf("|"); for(int i=0;i<K;i++) printf("%d",(R>>i)&1); printf("{%ld}\n",rt);}
long idx(uint64_t v){ for(long i=0;i<qn;i++) if(Q[i]==v) return i; return -1;}
void trace(long i){ long c=i; uint64_t chain[12]; int n=0; while(n<12){ chain[n++]=Q[c]; if(PAR[c]==(uint64_t)-1) break; c=idx(PAR[c]); if(c<0)break;} for(int j=n-1;j>=0;j--) show(chain[j]); }
int main(int argc,char**argv){
  K=atoi(argv[1]); LIMIT=atol(argv[2]); DFA AL=rd(argv[3]), AR=rd(argv[4]);
  LB=1; while((1<<LB)<AL.n) LB++;
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=M+7*q+3*b; if(p[2]=='-'){Nx[q][b]=-1;continue;} W[q][b]=p[0]-'0';Mv[q][b]=p[1]=='R'?1:-1;Nx[q][b]=p[2]-'A';}
  HS=1; while(HS<2*(uint64_t)LIMIT) HS<<=1; H=calloc(HS,8); Q=malloc(8*LIMIT); PAR=malloc(8*LIMIT);
  unsigned MK=(1u<<K)-1;
  add(ENC(0,0,0,0,0),(uint64_t)-1);
  // L bits: bit0 = nearest cell; R bits: bit0 = head cell, bit K-1 farthest
  while(qh<qn){ uint64_t v=Q[qh++]; int s=v&7; unsigned L=(v>>3)&MK, R=(v>>(3+K))&MK; long lt=(v>>(3+2*K))&((1ull<<LB)-1), rt=v>>(3+2*K+LB);
    int x=R&1; if(Nx[s][x]<0){printf("HALT\n"); trace(qh-1); return 0;}
    int w=W[s][x], s2=Nx[s][x];
    if(Mv[s][x]==1){ int far=(L>>(K-1))&1; int lt2=AL.d[lt][far]; if(lt2<0){printf("DEADL\n"); trace(qh-1); return 0;}
      unsigned L2=((L<<1)|w)&MK; unsigned Rb=R>>1;
      for(int j=AR.po[rt];j<AR.po[rt+1];j++){int p=AR.pre[j]>>1,y=AR.pre[j]&1; add(ENC(s2,L2,Rb|((unsigned)y<<(K-1)),lt2,p),v);} 
      if(AR.po[rt]==AR.po[rt+1]){printf("STUCKR\n"); trace(qh-1); return 0;}
    } else { int far=(R>>(K-1))&1; int rt2=AR.d[rt][far]; if(rt2<0){printf("DEADR\n"); trace(qh-1); return 0;}
      unsigned R2=((((R&~1u)|w)<<1)|(L&1))&MK; unsigned Lb=L>>1;
      for(int j=AL.po[lt];j<AL.po[lt+1];j++){int p=AL.pre[j]>>1,y=AL.pre[j]&1; add(ENC(s2,Lb|((unsigned)y<<(K-1)),R2,p,rt2),v);} 
      if(AL.po[lt]==AL.po[lt+1]){printf("STUCKL\n"); trace(qh-1); return 0;}
    }
  }
  printf("CLOSED %ld\n",qn); return 0;
}
