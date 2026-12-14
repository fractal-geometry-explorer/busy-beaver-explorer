/* C port of events.py: distinct letter-position call events of T45 over phases [t1,t2).
   usage: evc t1 t2 [t3 ...]  (consecutive phase starts; events of each phase use its own letter boundaries) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static const char *M="1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE";
int Tw[6][2],Tm[6][2],Ts[6][2];
#define N (1<<17)
unsigned char tape[N]; long pos=N/2; int st=0; long lo=N/2,hi=N/2;
#define MAXK 4096
long B[MAXK+1]; int nk; int leftk[N]; int rightk[N];
typedef struct {char *s; uint64_t h; long long c;} Ent;
#define HS (1<<20)
Ent tab[HS];
char act[MAXK][4096]; int actlen[MAXK]; int actv[MAXK]; char before[MAXK][40]; char cs[MAXK];
int lastsub[MAXK]; int runcnt[MAXK];
static uint64_t hh(const char*s){uint64_t h=1469598103934665603ULL;while(*s){h^=(unsigned char)*s++;h*=1099511628211ULL;}return h;}
void add(const char*s){uint64_t h=hh(s);size_t i=h&(HS-1);while(tab[i].s){if(tab[i].h==h&&!strcmp(tab[i].s,s)){tab[i].c++;return;}i=(i+1)&(HS-1);}tab[i].s=strdup(s);tab[i].h=h;tab[i].c=1;}
void content(int k,char*o){int n=0;for(long c=B[k];c<B[k+1];c++)o[n++]='0'+tape[c];o[n]=0;}
void step(){int b=tape[pos];if(Tw[st][b]<0){printf("HALT\n");exit(1);}tape[pos]=Tw[st][b];pos+=Tm[st][b];st=Ts[st][b];if(pos<lo)lo=pos;if(pos>hi)hi=pos;}
int main(int argc,char**argv){
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=M+7*i+3*b;if(t[2]=='-'){Tw[i][b]=-1;continue;}Tw[i][b]=t[0]-'0';Tm[i][b]=t[1]=='R'?1:-1;Ts[i][b]=t[2]-'A';}
  long long t=0; long long LIM=atoll(argv[1]); long lastL=-100; int started=0; long long lastv=-10;
  /* phases start at NEW visits: head at the leftmost cell in state E with L != last L + 2 */
  while(t<LIM){
    if(started==0){ step(); t++;
      if(pos==lo && st==4 && t-lastv>2){ lastv=t; long L=0; while(tape[pos+1+L]==1)L++; int isnew=(L!=lastL+2); lastL=L; if(isnew && t>=900){started=1;} }
      continue; }
    /* parse word at visit: head, 1s, 0, W */
    long i=pos+1; while(tape[i]==1)i++; long w0=i+1;
    nk=0; B[0]=w0; long x=w0;
    while(1){ if(x>hi||tape[x]!=1||x+1>hi)break; long k=x+2; while(k<=hi&&tape[k]==1)k++; long r=k-(x+2); if(k>hi||r%2==0)break; x=k+1; B[++nk]=x; if(nk>=MAXK)break;}
    memset(leftk,-1,sizeof leftk);memset(rightk,-1,sizeof rightk);
    for(int k=0;k<nk;k++){leftk[B[k]]=k;rightk[B[k+1]]=k;actv[k]=0;}
    printf("PHASE %lld letters %d\n",t,nk); fflush(stdout);
    while(t<LIM){
      int b=tape[pos]; long old=pos; int nmv=Tm[st][b];
      step(); t++;
      if(nmv==1 && leftk[pos]>=0 && pos==old+1){int k=leftk[pos]; /* entering token k from the left */
         actv[k]=1; content(k,before[k]); cs[k]="ABCDEF"[st]; actlen[k]=0; act[k][0]=0; runcnt[k]=0;}
      if(nmv==1 && rightk[pos]>=0 && actv[rightk[pos]]){int k=rightk[pos]; /* sub-call out of k */
         actlen[k]+=sprintf(act[k]+actlen[k]," %c","ABCDEF"[st]); if(actlen[k]>4000){fprintf(stderr,"long\n");exit(2);} }
      if(nmv==-1 && rightk[old]>=0 && actv[rightk[old]]){int k=rightk[old]; act[k][actlen[k]++]="ABCDEF"[st]; act[k][actlen[k]]=0;
         /* compress repeats of " BE" */
         if(actlen[k]>=6 && !strcmp(act[k]+actlen[k]-6," BE BE")){}
      }
      if(nmv==-1 && leftk[old]>=0 && actv[leftk[old]]){int k=leftk[old]; char after[40]; content(k,after);
         /* run-length compress the sub-call list */
         char out[8192]; int on=0; char *s=act[k]; char prev[8]=""; int cnt=0;
         char *tok=strtok(s," ");
         while(1){ if(tok&&!strcmp(tok,prev)){cnt++;} else { if(cnt){on+=sprintf(out+on,cnt>1?"%s*%d ":"%s ",prev,cnt);} if(!tok)break; strcpy(prev,tok);cnt=1;} tok=strtok(NULL," ");}
         if(on)out[--on]=0; else out[0]=0;
         char ev[9000]; sprintf(ev,"%16s %c> [%s] <%c %s",before[k],cs[k],out,"ABCDEF"[st],after); add(ev); actv[k]=0;}
      if(nmv==-1 && pos==lo && st==4 && t-lastv>2){ lastv=t; long L=0; while(tape[pos+1+L]==1)L++; int isnew=(L!=lastL+2); lastL=L; if(isnew) break; }
    }
  }
  for(size_t i=0;i<HS;i++) if(tab[i].s) printf("%14lld  %s\n",tab[i].c,tab[i].s);
}
