// zb MACHINE W SAMPLES MAXSTATES : BFS over left windows (W pairs exact) + n mod 3, with random phase-2 bulk beyond
#include "tm.h"
#include <stdint.h>
tm_machine m; int W, S; int maxlen=0;
#define TL 4096
typedef struct { char w[512]; int nm; int len; } Key; int MARG=6;
Key *Q; int nq=0, cap;
// hash set
#define HS (1<<24)
int *ht;
uint64_t hk(Key*k){uint64_t h=1469598103934665603ULL; for(int i=0;i<2*k->len;i++){h^=k->w[i];h*=1099511628211ULL;} h^=k->nm*7+k->len*131; h*=1099511628211ULL; return h;}
int find_or_add(Key*k,int*isnew){uint64_t h=hk(k)&(HS-1); while(ht[h]>=0){Key*o=&Q[ht[h]]; if(o->nm==k->nm && o->len==k->len && !memcmp(o->w,k->w,2*k->len)){*isnew=0;return ht[h];} h=(h+1)&(HS-1);} if(nq>=cap){*isnew=-1;return -1;} Q[nq]=*k; ht[h]=nq; *isnew=1; return nq++;}
unsigned rng=12345; unsigned rnd(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
// returns 0 ok (out filled), 1 halt, 2 overflow (off-lattice beyond W), 3 step limit
int trip(Key*k, Key*out, int bulk){
  static unsigned char t[TL]; memset(t,0,TL);
  int n=0; // pairs
  // choose total pairs n with n%3==k->nm and n>=W+bulk
  n=k->len+bulk; while(n%3!=k->nm) n++;
  int lo=1000; for(int i=0;i<2*k->len;i++) t[lo+i]=k->w[i]-'0';
  for(int i=k->len;i<n;i++){ int def = (i==n-1) || (((n-1-i)%3==2) && (rnd()&1)); t[lo+2*i]=def?0:1; t[lo+2*i+1]=0; }
  int hi=lo+2*n-1; int h=hi-1, q=3; int L=lo, H=hi;
  for(long st=0; st<2000000; st++){
    int y=t[h]; int s=m.s[q][y]; if(s<0) return 1;
    int ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s; if(h<L)L=h; if(h>H)H=h; if(h<2||h>TL-2) return 3;
    if(ph==H && h==H-1 && q==3 && ((H-L+1)%2==0)){
      int nn=(H-L+1)/2;
      int z=-1; for(int i=0;i<nn-1;i++){ int a=t[L+2*i], b=t[L+2*i+1]; if(b!=0 || (a==0 && (nn-1-i)%3!=2)) z=i; }
      int len=z+1+MARG; if(len<4+MARG) len=4+MARG; if(len>W) return 2; if(len>nn-2) return 2;
      for(int i=0;i<2*len;i++) out->w[i]='0'+t[L+i]; out->len=len; out->nm=nn%3; if(len>maxlen)maxlen=len;
      return 0; }
  }
  return 3;
}
int main(int c,char**v){ tm_parse(v[1],&m); W=atoi(v[2]); S=atoi(v[3]); cap=atoi(v[4]);
  Q=malloc((size_t)cap*sizeof(Key)); ht=malloc(sizeof(int)*HS); memset(ht,-1,sizeof(int)*HS);
  char line[1<<16]; long cnt[4]={0}; int isnew;
  // seeds from stdin: lines with even-length D-record strings
  while(fgets(line,sizeof line,stdin)){ int L=strlen(line); while(L&&(line[L-1]=='\n'))line[--L]=0; if(L%2) continue; if(getenv("MARG"))MARG=atoi(getenv("MARG")); Key k; int nn=L/2; int z=-1; for(int i=0;i<nn-1;i++){ if(line[2*i+1]!='0'||(line[2*i]=='0'&&(nn-1-i)%3!=2)) z=i;} k.len=z+1+MARG; if(k.len<4+MARG)k.len=4+MARG; memcpy(k.w,line,2*k.len); k.nm=nn%3; find_or_add(&k,&isnew);} 
  fprintf(stderr,"seeds %d\n",nq);
  for(int i=0;i<nq;i++){ Key k=Q[i];
    for(int s=0;s<S;s++){ Key o; int r=trip(&k,&o,40+(int)(rnd()%60)); cnt[r]++;
      if(r==1||r==2){ if(cnt[r]<=3){ printf("%s %d: %.*s nm%d\n", r==1?"HALT":"OVER", i, 2*k.len, k.w, k.nm);} continue; }
      if(r==0){ find_or_add(&o,&isnew); if(isnew<0){printf("CAP\n"); goto done;} } }
    if(i%10000==0) fprintf(stderr,"i %d nq %d ok %ld halt %ld over %ld lim %ld\n",i,nq,cnt[0],cnt[1],cnt[2],cnt[3]);
  }
 done:
  printf("maxlen %d ",maxlen); printf("states %d ok %ld halt %ld over %ld lim %ld\n",nq,cnt[0],cnt[1],cnt[2],cnt[3]);
}
