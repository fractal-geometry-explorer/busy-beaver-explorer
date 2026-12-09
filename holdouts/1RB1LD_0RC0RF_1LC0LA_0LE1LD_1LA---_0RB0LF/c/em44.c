// Event map of 1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF (py/passmap.py), as c/passrun.c, with checkpoints:
// the run from 2^40 to 2^44 events was made with it, in stretches of about 2 hours resumed from state.txt.
// usage: em44 TARGET            run (resume from $LR_CKPT/state.txt, else from L [7, 2] at event 1)
//        em44 --verify FILE     replay the PRE state stored in FILE up to its STATE event and compare (exit 0 = ok)
// state.txt: "STATE ev next nextck n l0..l(n-1)", "STATS maxn near minb cnt small s50 s100 s200",
//            "PRE ev n l0..", then "LOG ..." lines (the per-doubling output so far). Exit 0 when done or the map
//            leaves its domain (then result.txt says so).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
typedef long long ll;
#define M 256
static ll l[M], o[M]; static int n;
static ll ev, nextd, nextck; static int maxn=2; static ll near_=0, minb=1LL<<62, cnt=0, small=0, s50=0,s100=0,s200=0;
static ll pev=0; static int pn=0; static ll pl[M]; static int havepre=0;
static char *logbuf=0; static size_t loglen=0, logcap=0;
static void addlog(const char*s){ size_t k=strlen(s); if(loglen+k+1>logcap){ logcap=(loglen+k+1)*2+4096; logbuf=realloc(logbuf,logcap);} memcpy(logbuf+loglen,s,k); loglen+=k; logbuf[loglen]=0; }
static int bad(ll v){ return v==1||v==2||v==3||v==5; }
static int badq(ll v){ return v==0||v==1||v==2||v==3||v==5; }
static char line[1<<16];
static void lst(char*b,const char*t,ll*a,int k,ll q){ int p=sprintf(b,"%s [",t); for(int i=0;i<k;i++) p+=sprintf(b+p,"%lld%s",a[i],i+1<k?", ":""); sprintf(b+p,"] %lld\n",q); }
static const char *dir;
static void wfile(const char*name,const char*data){ char t[4096],f[4096]; snprintf(t,sizeof t,"%s/%s.tmp",dir,name); snprintf(f,sizeof f,"%s/%s",dir,name);
  FILE*F=fopen(t,"w"); if(!F){perror(t);exit(1);} fputs(data,F); fflush(F); fsync(fileno(F)); fclose(F); if(rename(t,f)){perror("rename");exit(1);} }
static void save(int done){
  size_t cap=loglen+65536; char*b=malloc(cap); int p=0;
  p+=sprintf(b+p,"STATE %lld %lld %lld %d",ev,nextd,nextck,n); for(int q=0;q<n;q++) p+=sprintf(b+p," %lld",l[q]); p+=sprintf(b+p,"\n");
  p+=sprintf(b+p,"STATS %d %lld %lld %lld %lld %lld %lld %lld\n",maxn,near_,minb,cnt,small,s50,s100,s200);
  if(havepre){ p+=sprintf(b+p,"PRE %lld %d",pev,pn); for(int q=0;q<pn;q++) p+=sprintf(b+p," %lld",pl[q]); p+=sprintf(b+p,"\n"); }
  if(loglen){ char*s=logbuf; while(*s){ char*e=strchr(s,'\n'); p+=sprintf(b+p,"LOG %.*s\n",(int)(e-s),s); s=e+1; } }
  wfile("state.txt",b);
  if(done) wfile("result.txt",logbuf?logbuf:"");
  ll tot=0; for(int q=0;q<n;q++) tot+=l[q]; unsigned long long h=1469598103934665603ULL; for(int q=0;q<n;q++){ h^=(unsigned long long)l[q]; h*=1099511628211ULL; }
  char pg[512]; sprintf(pg,"%sevent %lld (2^%.3f) blocks %d ones %lld hash %016llx\n",done?"done ":"",ev,__builtin_log2((double)ev),n,tot,h); wfile("PROGRESS",pg);
  free(b); }
static int load(const char*path){ FILE*F=fopen(path,"r"); if(!F) return 0; char *buf=malloc(1<<26); int got=0;
  while(fgets(buf,1<<26,F)){ char*s=buf;
    if(!strncmp(s,"STATE ",6)){ int k; sscanf(s+6,"%lld %lld %lld %d%n",&ev,&nextd,&nextck,&n,&k); s+=6+k; for(int q=0;q<n;q++){ int kk; sscanf(s,"%lld%n",&l[q],&kk); s+=kk; } got=1; }
    else if(!strncmp(s,"STATS ",6)) sscanf(s+6,"%d %lld %lld %lld %lld %lld %lld %lld",&maxn,&near_,&minb,&cnt,&small,&s50,&s100,&s200);
    else if(!strncmp(s,"PRE ",4)){ int k; sscanf(s+4,"%lld %d%n",&pev,&pn,&k); s+=4+k; for(int q=0;q<pn;q++){ int kk; sscanf(s,"%lld%n",&pl[q],&kk); s+=kk; } havepre=1; }
    else if(!strncmp(s,"LOG ",4)) addlog(s+4); }
  fclose(F); free(buf); return got; }
// one step of the map; returns 0 normally, 1 if the map left its domain (message in line)
static int step(void){
    int i=0,k=0; ll cur=l[0];
    if(n==1){ lst(line,"LEFT DOMAIN single",l,n,0); return 1; }
    for(;;){ ll j=cur/3; int r=cur%3;
      if(i>0 && bad(cur)){ int p=sprintf(line,"event %lld: nested value %lld at position %d\n",ev,cur,i); lst(line+p,"LEFT DOMAIN L",l,n,0); return 1; }
      if(i==n-1){
        ll Q=cur-2; ev++;
        for(;;){ if(badq(Q)){ int p=sprintf(line,"event %lld: right-end block %lld\n",ev,Q); lst(line+p,"LEFT DOMAIN Riii from L",l,n,Q); p+=strlen(line+p); lst(line+p,"X",o,k,Q); return 1; }
          ll t=Q/3; int rr=Q%3; ev++;
          if(rr==2){ o[k++]=t+2; Q=2*t; continue; }
          if(rr==1){ o[k++]=t+1; Q=2*t+3; ev++; o[0]++; memcpy(l,o,k*sizeof(ll)); l[k]=Q-1; l[k+1]=2; n=k+2; break; }
          o[0]++; memcpy(l,o,k*sizeof(ll)); l[k]=t-1; l[k+1]=2*t+5; n=k+2; break; }
        break; }
      if(r==1){ o[k++]=j+1; cur=l[i+1]+2*j; i++; continue; }
      if(r==2){ ll b=l[i+1]+2*j+5; int rest=n-(i+2);
        if(k==0 && j==0){ if(rest>=1){ l[0]=b; l[1]=l[2]+2; memmove(l+2,l+3,(n-3)*sizeof(ll)); n-=1; } else { l[0]=b; l[1]=2; n=2; } ev++; break; }
        memmove(l+k+2,l+i+2,rest*sizeof(ll)); memcpy(l,o,k*sizeof(ll)); l[k]=j-1; l[k+1]=b; n=k+2+rest; l[0]++; ev++; break; }
      if(i+2<n){ ll b=l[i+1]+2*j, d=l[i+2]+2; int rest=n-(i+3);
        memmove(l+k+3,l+i+3,rest*sizeof(ll)); memcpy(l,o,k*sizeof(ll)); l[k]=j; l[k+1]=b; l[k+2]=d; n=k+3+rest; l[0]++; ev++; break; }
      { ll Q=l[i+1]+2*j+1; o[k++]=j; ev+=2; o[0]++; memcpy(l,o,k*sizeof(ll)); l[k]=Q-1; l[k+1]=2; n=k+2; break; }
    }
    if((l[0]==1||l[0]==4||l[0]==7)&&n>=2){ if(l[1]<minb) minb=l[1]; cnt++; if(l[1]<1000) small++; if(l[1]<=50) s50++; if(l[1]<=100) s100++; if(l[1]<=200) s200++; }
    if(n>maxn) maxn=n; if(n>M-8){ sprintf(line,"list too long at event %lld\n",ev); return 1; }
    if(n>2){ for(int q=1;q<n-1;q++) if(l[q]<=7){ near_++; break; } }
    return 0; }
int main(int c,char**v){
  if(c>2 && !strcmp(v[1],"--verify")){ dir="."; if(!load(v[2])){ fprintf(stderr,"no STATE\n"); return 1; }
    if(n<2||n>M-8){ fprintf(stderr,"bad n\n"); return 1; } for(int q=0;q<n;q++) if(l[q]<=0){ fprintf(stderr,"nonpositive block\n"); return 1; }
    if(!havepre){ printf("verify: no PRE (seed state), invariants ok at event %lld\n",ev); return 0; }
    ll tev=ev; int tn=n; ll tl[M]; memcpy(tl,l,sizeof tl); ev=pev; n=pn; memcpy(l,pl,pn*sizeof(ll));
    while(ev<tev) if(step()){ fprintf(stderr,"replay left domain\n"); return 1; }
    if(ev!=tev||n!=tn||memcmp(l,tl,n*sizeof(ll))){ fprintf(stderr,"replay MISMATCH at event %lld\n",ev); return 1; }
    printf("verify: replayed PRE %lld -> STATE %lld, identical\n",pev,tev); return 0; }
  ll N=(ll)atof(v[1]); dir=getenv("LR_CKPT")?getenv("LR_CKPT"):".";
  char path[4096]; snprintf(path,sizeof path,"%s/state.txt",dir);
  if(load(path)) fprintf(stderr,"resumed at event %lld\n",ev);
  else { l[0]=7; l[1]=2; n=2; ev=1; nextd=1; nextck=1LL<<33; }
  ll ckev=getenv("EM_CKEV")?atoll(getenv("EM_CKEV")):(1LL<<33); int pending=0; ll pendto=0;
  while(ev<N){
    if(step()){ addlog(line); save(1); printf("%s",line); return 0; }
    if(ev>=nextck && !pending){ pev=ev; pn=n; memcpy(pl,l,n*sizeof(ll)); pending=1; pendto=ev+(1LL<<22); nextck=ev+ckev; }
    if(pending && ev>=pendto){ for(int q=0;q<n;q++) if(l[q]>(1LL<<60)){ addlog("overflow risk, stopped\n"); save(1); return 3; } havepre=1; pending=0; save(0); }
    if(ev>=nextd){ ll tot=0; for(int q=0;q<n;q++) tot+=l[q];
      int p=sprintf(line,"event %lld: ones %lld; since last line: %lld states with first block 1,4,7; min second %lld; <=50: %lld <=100: %lld <=200: %lld <1000: %lld\n",ev,tot,cnt,minb,s50,s100,s200,small);
      lst(line+p,"STATE",l,n,0); addlog(line); printf("%s",line); fflush(stdout);
      s50=s100=s200=0; minb=1LL<<62; cnt=0; small=0; while(nextd<=ev) nextd*=2; }
  }
  { ll tot=0; for(int q=0;q<n;q++) tot+=l[q]; sprintf(line,"done: event %lld, %d blocks, %lld ones, max blocks %d\n",ev,n,tot,maxn); addlog(line); lst(line,"L",l,n,0); addlog(line); }
  havepre=0; save(1); printf("finished at event %lld\n",ev); return 0; }
