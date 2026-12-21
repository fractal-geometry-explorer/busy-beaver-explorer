// zb3 MACHINE E KS GCAP SAMPLES CAP < seeds : BFS over abstract D-record states:
// exact prefix E pairs + nm (n mod 3) + up to KS segments beyond E (phase rel. right end, gap before, capped at GCAP); contents random
#include "tm.h"
#include <stdint.h>
tm_machine m; int E,KS,GCAP,S,cap; int LMAX=12, BULK=40;
typedef struct { char p[128]; int nm, ns; signed char ph[16], gap[16]; } Key;
Key*Q; int nq=0; int*ht; 
#define HS (1<<24)
uint64_t hk(Key*k){uint64_t h=1469598103934665603ULL; for(int i=0;i<2*E;i++){h^=k->p[i];h*=1099511628211ULL;} h^=k->nm;h*=1099511628211ULL; h^=k->ns;h*=1099511628211ULL; for(int i=0;i<k->ns;i++){h^=k->ph[i]*64+k->gap[i];h*=1099511628211ULL;} return h;}
int same(Key*a,Key*b){ if(a->nm!=b->nm||a->ns!=b->ns||memcmp(a->p,b->p,2*E))return 0; for(int i=0;i<a->ns;i++) if(a->ph[i]!=b->ph[i]||a->gap[i]!=b->gap[i]) return 0; return 1;}
int add(Key*k,int*nw){uint64_t h=hk(k)&(HS-1); while(ht[h]>=0){ if(same(&Q[ht[h]],k)){*nw=0;return ht[h];} h=(h+1)&(HS-1);} if(nq>=cap){*nw=-1;return -1;} Q[nq]=*k; ht[h]=nq; *nw=1; return nq++;}
const char*RP[8]={"101010101010101010101010001000","101010001010101010101010101000","101010101010101010001010101000","001010001010101010101010001000","101010101010001010001010001000","101010001010101010001010101000","101010101010101010101010101000","001010001010001010001010001000"};
unsigned rng=12345; unsigned rnd(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
// abstract a pair string (chars '0'/'1' cells), n pairs. returns 0 ok, 2 overflow
int DBG=0; int abstr(const unsigned char*t,int n,Key*k){ if(DBG){for(int i=0;i<2*n;i++)putchar(48+t[i]);putchar(10);}
  for(int i=0;i<2*E;i++) k->p[i]='0'+t[i]; k->nm=n%3; k->ns=0;
  int last=E-1; int curph=-1;
  if(n<E+16) return 2; { int okr=0; for(int r=0;r<8;r++){ int ok=1; for(int j=0;j<30;j++) if(t[2*(n-15)+j]!=RP[r][j]-'0'){ok=0;break;} if(ok){okr=1;break;} } if(!okr){ if(DBG)printf("rightend\n"); return 2;} }
  for(int i=E;i<n-15;i++){ int a=t[2*i],b=t[2*i+1]; if(b!=0){ if(DBG)printf("junction at %d\n",i); return 2;} if(a) continue;
    int ph=((n-1-i)%3+3)%3;
    if(ph!=curph){ if(k->ns>=KS){ if(DBG)printf("segs at %d\n",i); return 2;} int g=i-last-1; if(g>GCAP)g=GCAP; k->ph[k->ns]=ph; k->gap[k->ns]=g; k->ns++; curph=ph; }
    last=i; }
  return 0; }
#define TL 8192
int trip(Key*k,Key*out){
  static unsigned char t[TL]; memset(t,0,TL);
  int lo=2000; int i=0;
  // positions: phase of pair i = (nm-1-i) mod 3 for final n with n%3==nm
  for(i=0;i<E;i++){t[lo+2*i]=k->p[2*i]-'0'; t[lo+2*i+1]=k->p[2*i+1]-'0';}
  for(int j=i;j<TL/2-lo/2-10;j++){t[lo+2*j]=1;t[lo+2*j+1]=0;}
  int pos=E;
  for(int s=0;s<k->ns;s++){
    int g=k->gap[s]; if(g==GCAP) g=GCAP+(rnd()%8);
    pos+=g; // first defect must be at phase ph: adjust by advancing? gap fixed exactly when < GCAP, so phase must match by construction
    int ph=(( (k->nm-1-pos)%3)+3)%3;
    if(ph!=k->ph[s]){ if(k->gap[s]<GCAP) return 4; while(ph!=k->ph[s]){pos++; ph=(((k->nm-1-pos)%3)+3)%3;} }
    t[lo+2*pos]=0; int len=(s==k->ns-1)? BULK+rnd()%BULK : 1+rnd()%LMAX;
    int lastd=pos;
    for(int q=1;q<len;q++){ int pp=pos+3*q; if(rnd()&1){t[lo+2*pp]=0; lastd=pp;} }
    pos=pos+3*(len-1)+1; // next segment gap counted from last defect actually
    pos=lastd+1;
  }
  // final: end n with n%3==nm, n-1 > pos+2 ; last defect at n-1 ; ensure no ph mismatch: positions after pos are sea
  int n=pos+15; while(n%3!=k->nm) n++;
  { const char*rp=RP[rnd()%8]; for(int j=0;j<30;j++) t[lo+2*(n-15)+j]=rp[j]-'0'; }
  int hi=lo+2*n-1; int h=hi-1,q=3,L=lo,H=hi; int nrec=0;
  for(long st=0;st<4000000;st++){ int y=t[h]; int s2=m.s[q][y]; if(s2<0) return 1;
    int ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s2; if(h<L)L=h; if(h>H)H=h; if(h<2||h>TL-2) return 3;
    if(ph==H && h==H-1 && q==3 && ((H-L+1)%2==0)){ int nn=(H-L+1)/2; int okp=1; for(int i=0;i<nn;i++) if(t[L+2*i+1]){okp=0;break;} if(okp||++nrec>20) return abstr(t+L,nn,out); } }
  return 3; }
int main(int c,char**v){ tm_parse(v[1],&m); E=atoi(v[2]); KS=atoi(v[3]); GCAP=atoi(v[4]); S=atoi(v[5]); cap=atoi(v[6]);
  if(getenv("LMAX"))LMAX=atoi(getenv("LMAX")); if(getenv("BULK"))BULK=atoi(getenv("BULK"));
  Q=malloc((size_t)cap*sizeof(Key)); ht=malloc(sizeof(int)*HS); memset(ht,-1,sizeof(int)*HS);
  static char line[1<<20]; int nw; long cnt[5]={0}; static unsigned char buf[1<<20];
  while(fgets(line,sizeof line,stdin)){ int L=strlen(line); while(L&&line[L-1]=='\n')line[--L]=0; if(L%2||L<2*E+10)continue; for(int i=0;i<L;i++)buf[i]=line[i]-'0'; Key k; if(abstr(buf,L/2,&k)==0) add(&k,&nw); }
  fprintf(stderr,"seeds %d\n",nq);
  for(int i=0;i<nq;i++){ Key k=Q[i];
    for(int s=0;s<S;s++){ Key o; int r=trip(&k,&o); cnt[r]++;
      if(r==1||r==2){ if(r==2&&cnt[r]==1&&getenv("DBG")){DBG=1; Key o2; rng=rng; trip(&k,&o2); DBG=0;} if(cnt[r]<=4){ printf("%s from %d: ",r==1?"HALT":"OVER",i); printf("%.*s nm%d",2*E,k.p,k.nm); for(int j=0;j<k.ns;j++)printf(" [ph%d g%d]",k.ph[j],k.gap[j]); printf("\n"); } continue; }
      if(r==0){ add(&o,&nw); if(nw<0){printf("CAP\n");goto done;} } } }
 done: printf("states %d ok %ld halt %ld over %ld lim %ld bad %ld\n",nq,cnt[0],cnt[1],cnt[2],cnt[3],cnt[4]);
  if(getenv("DUMP")) for(int i=0;i<nq;i++){ Key*k=&Q[i]; printf("S %.*s nm%d",2*E,k->p,k->nm); for(int j=0;j<k->ns;j++)printf(" [ph%d g%d]",k->ph[j],k->gap[j]); printf("\n"); }
}
