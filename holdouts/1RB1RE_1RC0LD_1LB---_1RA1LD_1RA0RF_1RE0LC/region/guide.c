// guide.c: is an abstract path of win.c real? exact lazy search (no forgetting) that must follow the path's tails.
#define main main0
#include "lazy.c"
#undef main
static char P[200][140]; static int PL[200]; static int np; static int bpr; static int deepest=0; static long nd=0;
static int match(S*s,int r){ int n=strlen(P[r]); if(K0-s->k!=PL[r])return 0; if(n<64){ return s->ln==n&&!memcmp(s->L,P[r],n);} return s->ln>=64&&!memcmp(s->L+s->ln-64,P[r],64); }
static void go(S*s,int r,int base){ // s at start of round r+1 (0-based path index r to be produced)
  for(;;){ int x=runround(s);
    if(x==2)return;
    if(x==1){ if(!match(s,r))return; if(r+1>deepest){deepest=r+1; printf("matched %d rounds; region read so far (top first): %.*s ; explicit %.*s\n",deepest,s->nfresh,s->rev,s->ln,s->L); fflush(stdout);} if(r+1==np){printf("REAL: full path matched\n");exit(0);} r++; base=s->nfresh; continue; }
    if(s->nfresh-base>=bpr||s->nfresh>=250)return;
    S*t=malloc(sizeof(S)); nd++;
    for(int b=0;b<2;b++){ *t=*s; memmove(t->L+1,t->L,t->ln); t->L[0]='0'+b; t->ln++; if(t->pos>=0)t->pos++; t->rev[t->nfresh++]='0'+b; go(t,r,base); }
    free(t); return; } }
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); bpr=atoi(argv[2]); while(fscanf(f,"%d %139s",&PL[np],P[np])==2)np++;
  S*s=calloc(1,sizeof(S)); s->k=K0; s->pos=-1; go(s,0,0); printf("not real: deepest match %d of %d rounds (%ld branch nodes)\n",deepest,np,nd); }
