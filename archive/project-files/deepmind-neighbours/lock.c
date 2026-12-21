#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// lock DM HO start STEPS : run DM and HO in lockstep; report divergences and reconvergence (same time).
typedef struct{int W[12],M[12],N[12];}TM;
void pt(TM*t,const char*m){for(int i=0;i<12;i++){const char*s=m+(i/2)*7+(i%2)*3;if(s[0]=='-'){t->N[i]=-1;continue;}t->W[i]=s[0]-'0';t->M[i]=s[1]=='R'?1:-1;t->N[i]=s[2]-'A';}}
#define L (1<<25)
int main(int c,char**v){TM a,b;pt(&a,v[1]);pt(&b,v[2]);int st=v[3][0]-'A';long N=atol(v[4]);
 unsigned char*ta=calloc(L,1),*tb=calloc(L,1);long pa=L/2,pb=L/2;int qa=st,qb=st;
 int div=0;long dstart=0,lo=L/2,hi=L/2;long ndiv=0,maxlen=0;long dlo=0,dhi=0;
 for(long s=0;s<N;s++){
   int ia=qa*2+ta[pa],ib=qb*2+tb[pb];
   if(a.N[ia]<0){printf("DM halts %ld\n",s);return 0;} if(b.N[ib]<0){printf("HO halts %ld\n",s);return 0;}
   if(!div && ia!=ib){div=1;dstart=s;dlo=pa;dhi=pa;ndiv++;}
   ta[pa]=a.W[ia];pa+=a.M[ia];qa=a.N[ia]; tb[pb]=b.W[ib];pb+=b.M[ib];qb=b.N[ib];
   if(pa<lo)lo=pa;if(pa>hi)hi=pa;if(pb<lo)lo=pb;if(pb>hi)hi=pb;
   if(div){ if(pa<dlo)dlo=pa;if(pa>dhi)dhi=pa;if(pb<dlo)dlo=pb;if(pb>dhi)dhi=pb;
     if(qa==qb&&pa==pb){ int eq=1; for(long k=dlo-2;k<=dhi+2;k++) if(ta[k]!=tb[k]){eq=0;break;}
       if(eq){ long len=s+1-dstart; if(len>maxlen)maxlen=len; if(ndiv<=5) printf("div %ld at step %ld reconverged after %ld steps\n",ndiv,dstart,len); div=0;}}
     if(div && s-dstart>100000){printf("no reconvergence: div at %ld\n",dstart);return 0;}
   }
 }
 printf("steps %ld divergences %ld max window %ld still_div %d\n",N,ndiv,maxlen,div);}
