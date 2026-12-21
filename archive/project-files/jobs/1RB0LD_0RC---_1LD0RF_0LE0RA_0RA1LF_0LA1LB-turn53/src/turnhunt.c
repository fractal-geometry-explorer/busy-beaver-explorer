/* turnhunt M TARGET_EVENTS MAXSTEPS: run M from blank, record record-alternation turns (step side L R state) in
   $LR_CKPT/events.txt, checkpoint every 2 min, exit 0 when TARGET_EVENTS turns are recorded or MAXSTEPS reached. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#define W (1<<16)
#define MAXE 200
typedef struct{unsigned long long magic;long long i,h,lo,hi;int st,last,ne;long long ev[MAXE][4];char evs[MAXE];unsigned char tp[W];}S;
#define MAGIC 0x5455524e48554e54ULL
static S s;
static void save(const char*d,char*M){char t[4096],f[4096];snprintf(t,4096,"%s/state.bin.tmp",d);snprintf(f,4096,"%s/state.bin",d);
FILE*o=fopen(t,"wb");fwrite(&s,sizeof s,1,o);fflush(o);fsync(fileno(o));fclose(o);rename(t,f);
snprintf(t,4096,"%s/events.txt.tmp",d);snprintf(f,4096,"%s/events.txt",d);o=fopen(t,"w");fprintf(o,"# %s\n",M);
for(int k=0;k<s.ne;k++)fprintf(o,"%lld %lld %lld %lld %c\n",s.ev[k][0],s.ev[k][1],s.ev[k][2],s.ev[k][3],s.evs[k]);fclose(o);rename(t,f);
snprintf(t,4096,"%s/PROGRESS.tmp",d);snprintf(f,4096,"%s/PROGRESS",d);o=fopen(t,"w");fprintf(o,"step=%lld turns=%d width=%lld\n",s.i,s.ne,s.hi-s.lo+1);fclose(o);rename(t,f);}
int main(int c,char**v){char*M=v[1];int TE=atoi(v[2]);long long MX=atoll(v[3]);const char*d=getenv("LR_CKPT")?getenv("LR_CKPT"):".";
int wr[8][2],dr[8][2],nx[8][2],ns=(strlen(M)+1)/7;
for(int q=0;q<ns;q++)for(int y=0;y<2;y++){const char*t=M+7*q+3*y;if(t[2]=='-'){nx[q][y]=-1;wr[q][y]=dr[q][y]=0;}else{wr[q][y]=t[0]-'0';dr[q][y]=t[1]=='R'?1:-1;nx[q][y]=t[2]-'A';}}
char p[4096];snprintf(p,4096,"%s/state.bin",d);FILE*f=fopen(p,"rb");
if(f){if(fread(&s,sizeof s,1,f)!=1||s.magic!=MAGIC){fprintf(stderr,"bad ckpt\n");return 1;}fclose(f);printf("resumed at %lld\n",s.i);}
else{memset(&s,0,sizeof s);s.magic=MAGIC;s.h=s.lo=s.hi=W/2;s.last=-1;}
time_t last=time(0);
while(s.ne<TE&&s.i<MX){long long h=s.h,lo=s.lo,hi=s.hi,i=s.i,end=i+500000000LL;int st=s.st,lst=s.last;unsigned char*tp=s.tp;
 for(;i<end;i++){int y=tp[h];int n=nx[st][y];if(n<0){fprintf(stderr,"HALT at %lld\n",i);s.i=i;s.h=h;s.st=st;save(d,M);return 0;}
  tp[h]=wr[st][y];h+=dr[st][y];st=n;
  if(h<lo){lo=h;if(lst!=0){lst=0;goto ev;}}else if(h>hi){hi=h;if(lst!=1){lst=1;goto ev;}}
  continue;
  ev: s.ev[s.ne][0]=i+1;s.ev[s.ne][1]=lst;s.ev[s.ne][2]=W/2-lo;s.ev[s.ne][3]=hi-W/2;s.evs[s.ne]='A'+st;s.ne++;if(s.ne>=TE){i++;break;}
  if(lo<2||hi>W-3){fprintf(stderr,"tape full\n");return 1;}}
 s.h=h;s.lo=lo;s.hi=hi;s.i=i;s.st=st;s.last=lst;
 if(time(0)-last>=120||s.ne>=TE){save(d,M);last=time(0);}}
save(d,M);printf("done %d turns at %lld\n",s.ne,s.i);return 0;}
