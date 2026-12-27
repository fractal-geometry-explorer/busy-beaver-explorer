// lazy.c: exhaustive search over ALL regions of 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC; a bit of the region is chosen (both ways) only when it is first read.
// Explore only paths on which the block stays strictly below its starting value; report the deepest loss.
// usage: lazy B target   (B = max revealed bits)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define LC 4096
typedef struct { char L[LC]; int ln; char W[LC]; int wn; long kb; int base; int st; int pos; long jn; long k; int rounds; int nfresh; char rev[256]; int inround; int maxloss; } S;
static long K0=1000; static int B,target; static long leaves_rec=0,leaves_bud=0,found=0,halts=0; static long budhist[16]; static int maxdd=0; static long nodes=0;
static long reclen[300];
// return: 0 need fresh bit; 1 round ended (k updated); 2 halt
static int runround(S*s){
  if(!s->inround){ s->wn=0; s->kb=s->k; s->st=0; s->pos=-1; s->jn=0; s->base=2; s->inround=1; }
  for(;;){
    if(s->inround==1){
    if(s->st==0){ if(!s->ln)return 0; if(s->pos>=0&&s->ln<=s->pos){fprintf(stderr,"read M\n");exit(2);} char x=s->L[--s->ln]; if(x=='1')s->W[s->wn++]='1'; else {s->L[s->ln++]='1';s->st=1;} }
    else {
      if(s->wn==0){ if(s->kb>0){s->kb--;s->W[s->wn++]='b';s->W[s->wn++]='a';s->W[s->wn++]='a';s->W[s->wn++]='1';} else if(s->base==2){s->W[s->wn++]='0';s->W[s->wn++]='1';s->base=0;} else {s->inround=2;continue;} }
      if(s->wn==3&&s->kb>0&&s->W[2]=='a'&&s->W[1]=='a'&&s->W[0]=='b'){
        if(s->pos>=0){fprintf(stderr,"second jump\n");exit(2);}
        s->L[s->ln++]='1'; s->pos=s->ln; s->jn=s->kb-1; s->L[s->ln++]='0';s->L[s->ln++]='0';s->L[s->ln++]='1'; s->kb=0; continue; }
      char x=s->W[s->wn-1];
      if(x=='1'&&!s->ln)return 0;
      s->wn--;
      if(x=='a')s->L[s->ln++]='0'; else if(x=='0')s->L[s->ln++]='1';
      else if(x=='1'){ if(s->pos>=0&&s->ln<=s->pos){fprintf(stderr,"read M\n");exit(2);} char y=s->L[--s->ln]; if(y=='1'){s->W[s->wn++]='a';s->W[s->wn++]='a';} else {s->W[s->wn++]='b';s->W[s->wn++]='1';} s->st=0; }
      else { if(s->wn==0){ if(s->kb>0){s->kb--;s->W[s->wn++]='b';s->W[s->wn++]='a';s->W[s->wn++]='a';s->W[s->wn++]='1';} else if(s->base==2){s->W[s->wn++]='0';s->W[s->wn++]='1';s->base=0;} }
        char y=s->wn?s->W[--s->wn]:'b'; if(y=='0')return 2; if(y=='a'){s->W[s->wn++]='b';s->W[s->wn++]='1';} else {s->W[s->wn++]='0';s->W[s->wn++]='1';} s->st=0; }
    }
    if(s->ln>LC-8||s->wn>LC-8){fprintf(stderr,"cap\n");exit(1);}
    } else { // end of round: strip words. inround==2: kacc in jn-like field
      long k2=0; int ln=s->ln; int pos=s->pos; long jn=s->jn;
      for(;;){ if(pos>=0&&ln==pos){k2+=jn;pos=-1;continue;}
        // need 4 bits above (pos or 0)
        int lo=pos>=0?pos:0;
        if(ln-lo>=4){ if(s->L[ln-4]=='0'&&s->L[ln-3]=='0'&&s->L[ln-2]=='1'&&s->L[ln-1]=='1'){ln-=4;k2++;continue;} break; }
        if(pos>=0){fprintf(stderr,"marker inside\n");exit(2);}
        // fewer than 4 explicit bits: are they a possible suffix of 0011?
        const char*w="0011"; int ok=1; for(int i=0;i<ln;i++) if(s->L[ln-1-i]!=w[3-i])ok=0;
        if(!ok)break;
        return 0; // need fresh bit (not mutated yet)
      }
      if(pos>=0){fprintf(stderr,"marker left\n");exit(2);}
      s->ln=ln; s->pos=-1; s->k=k2; s->inround=0; s->rounds++; return 1;
    }
  }
}
static void dfs(S*s){
  nodes++;
  for(;;){
    int r=runround(s);
    if(r==2){halts++; printf("HALT rev=%.*s rounds=%d k=%ld\n",s->nfresh,s->rev,s->rounds,s->k); return;}
    if(r==1){ long loss=K0-s->k; if(loss>s->maxloss)s->maxloss=(int)loss;
      if(loss<=0){leaves_rec++; reclen[s->rounds<299?s->rounds:299]++; return;}
      if(loss>maxdd){maxdd=(int)loss; printf("loss %ld after %d rounds, %d bits: (top first) %.*s\n",loss,s->rounds,s->nfresh,s->nfresh,s->rev); fflush(stdout);}
      if(loss>=target){found++; return;}
      continue; }
    // need a fresh bit
    if(s->nfresh>=B){leaves_bud++; budhist[s->maxloss<15?s->maxloss:15]++; return;}
    S*t=malloc(sizeof(S));
    for(int b=0;b<2;b++){ *t=*s; memmove(t->L+1,t->L,t->ln); t->L[0]='0'+b; t->ln++; if(t->pos>=0)t->pos++; t->rev[t->nfresh++]='0'+b; dfs(t); }
    free(t); return;
  }
}
int main(int argc,char**argv){ B=atoi(argv[1]); target=atoi(argv[2]); S*s=calloc(1,sizeof(S)); s->k=K0; s->pos=-1; dfs(s);
  printf("B=%d nodes=%ld recovered=%ld budget=%ld found=%ld halts=%ld maxloss=%d\n",B,nodes,leaves_rec,leaves_bud,found,halts,maxdd);
  printf("budget leaves by max loss so far:"); for(int i=0;i<8;i++)printf(" %ld",budhist[i]); printf("\nrecovered by rounds:"); for(int i=0;i<40;i++)printf(" %ld",reclen[i]); printf("\n"); }
