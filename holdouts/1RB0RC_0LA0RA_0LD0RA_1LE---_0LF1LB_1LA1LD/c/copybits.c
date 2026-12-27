// copybits MACHINE STEPS : the copy-bit stream of the defect-sea pair, from the real machine.
// At each D-turn (zone.py's definition: head leaves the right end leftwards in state D, last two cells 00) print
//   turn  step  len  c  bit
// c = zone length as in py/zone.py split() (-1 BADEND/SHORT), bit = parity of on-lattice slot defects (pair 00 at
// right-index = 2 mod 3) in the bulk cells[c:], i.e. the mode (1 = copy) in which the next leftward sweep reaches the zone.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2];
int main(int c,char**v){
  const char*M=v[1]; for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*t=M+7*q+3*y; if(t[2]=='-'){S[q][y]=-1;continue;} W[q][y]=t[0]-'0';D[q][y]=t[1]=='R'?1:-1;S[q][y]=t[2]-'A';}
  long long N=atoll(v[2]); long long SZ=1LL<<28; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; long long turns=0;
  for(long long i=0;i<N;i++){int y=t[h];int s=S[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
    long long ph=h; t[h]=W[q][y]; h+=D[q][y]; q=s;
    if(h<lo)lo=h; if(h>hi)hi=h;
    else if(ph==hi && h<ph && q==3 && t[hi]==0 && t[hi-1]==0){ turns++;
      long long n=hi-lo+1, off=n%2, P=(n-off)/2, last=-1; const unsigned char*x=t+lo;
      // rightmost irregular pair: scan from the right
      for(long long j=P-1;j>=0;j--){ long long st=off+2*j, idx=P-1-j; int a=x[st],b=x[st+1];
        if((a==1&&b==0)||(a==0&&b==0&&(idx==0||idx%3==2))) continue; last=st+1; break; }
      if(off && last<0) last=0;
      long long cc=last+7; if(cc<12)cc=12; if((n-cc)%2)cc++;
      if(n-cc<6){ printf("%lld %lld %lld -1 -1\n",turns,i+1,n); continue; }
      int par=0; long long BP=(n-cc)/2;
      for(long long idx=2;idx<BP;idx+=3){ long long st=n-2-2*idx; if(x[st]==0&&x[st+1]==0) par^=1; }
      printf("%lld %lld %lld %lld %d\n",turns,i+1,n,cc,par);
    } }
  fprintf(stderr,"done turns %lld len %lld\n",turns,hi-lo+1); return 0; }
