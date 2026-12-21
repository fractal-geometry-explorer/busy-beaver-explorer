// rnde2 MACHINE TRIALS STEPS NFEAT MAXGAP JFRAC JJMODE recfile ; JJMODE 0 any odd, 1 = 3 mod 4, 2 = 1 mod 4 forced
#include "tm.h"
unsigned rng=7; unsigned rnd(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
int main(int c,char**v){ tm_machine m; tm_parse(v[1],&m); int T=atoi(v[2]); long long N=atoll(v[3]); int NF=atoi(v[4]), MG=atoi(v[5]); double JF=atof(v[6]); int JM=atoi(v[7]);
 static char rec[1<<22]; FILE*f=fopen(v[8],"r"); if(fscanf(f,"%*s %*s %s",rec)!=1) return 1; fclose(f); int RL=strlen(rec);
 long long SZ=1<<24; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<T;tr++){ memset(t,0,SZ); long long lo=SZ/2;
   // features: start from the record's first feature region: copy record up to and including its first 60 cells
   int P0=60; for(int i=0;i<P0;i++) t[lo+i]=rec[i]-'0';
   // find last feature in the copied part
   int lastj=-1; char lt=0; for(int j=0;j<P0-1;j++) if(rec[j]==rec[j+1]){lastj=j; lt=rec[j]=='0'?'D':'J';}
   if(lastj<0) return 2;
   long long pos=lastj; char typ=lt; 
   // features list then render cells after lastj+1
   long long fp[4096]; char ft[4096]; int nf=0;
   for(int k=0;k<NF;k++){ char nt = (rnd()%1000 < JF*1000)?'J':'D'; long long g; int MING=getenv("MING")?atoi(getenv("MING")):0;
     if(nt==typ){ g = 2*(1+rnd()%(MG/2))+1; if(nt=='J'&&JM==1){ while(g%4!=3) g++; } if(nt=='J'&&JM==2){ while(g%4!=1) g++; } }
     else { g = 2*(1+rnd()%(MG/2)); if(typ=='D' && nt=='J' && getenv("DJ6")) { while(g%6) g+=2; } }
     while(g<MING) g+=4; pos+=g; if(pos<=lastj+1) pos+=4; fp[nf]=pos; ft[nf]=nt; nf++; typ=nt; }
   // render: after lastj: s[lastj]=s[lastj+1]=val; then alternate, with doubles at fp
   int val = (lt=='D')?0:1; long long j=lastj+1; t[lo+j]=val; int fi=0;
   long long end = fp[nf-1]+30;
   for(j=lastj+2; j<=end; j++){ if(fi<nf && j-1==fp[fi]){ t[lo+j]=t[lo+j-1]; fi++; } else t[lo+j]=1-t[lo+j-1]; }
   // check features consistency: verify doubles at intended positions
   // append real suffix aligned: suffix last 8 cells of the record, ensure alternation at junction
   const char*suf=rec+RL-8; if(t[lo+end]==suf[0]-'0'){ end++; t[lo+end]=1-t[lo+end-1]; }
   for(int i=0;suf[i];i++){ end++; t[lo+end]=suf[i]-'0'; }
   long long hi=lo+end, h=hi-1; int q=2;
   for(long long s=0;s<N;s++){ int y=t[h]; int s2=m.s[q][y]; if(s2<0){halts++; if(halts<=12){ printf("halt q%c h%lld:",'A'+q,h-lo); for(long long z=h-40;z<=h+40;z++){ if(z==h)putchar('['); putchar('0'+t[z]); if(z==h)putchar(']');} printf("\n"); } break;} t[h]=m.w[q][y]; h+=m.d[q][y]; q=s2; if(h<2||h>SZ-3) break; }
 }
 printf("trials %d halts %d\n",T,halts); }
