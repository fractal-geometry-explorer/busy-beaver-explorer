// k-gram growth at turn-detection instants. usage: kg TM STEPS H K
#include <bits/stdc++.h>
using namespace std;
int W[8][2],MV[8][2],NX[8][2];
int main(int argc,char**argv){ string s=argv[1]; long long N=atoll(argv[2]); int H=atoi(argv[3]); int K=atoi(argv[4]);
 {int st=0; for(size_t p=0;p<s.size();){ if(s[p]=='_'){p++;continue;} for(int r=0;r<2;r++){ string t=s.substr(p,3);p+=3; if(t[2]=='-'){NX[st][r]=-1;}else{W[st][r]=t[0]-'0';MV[st][r]=t[1]=='R'?1:-1;NX[st][r]=t[2]-'A';}} st++;}}
 const long long SZ=1LL<<26; vector<unsigned char> tape(SZ,0); long long pos=SZ/2; int st=0; int dir=1; long long ext=pos;
 long long lo=pos,hi=pos; // region touched since last event of each type (track since last event overall, two types alternate: use union of last two)
 long long plo=pos,phi=pos;
 unordered_set<unsigned long long> S; S.reserve(1<<22);
 FILE*dump=getenv("DUMPF")?fopen(getenv("DUMPF"),"w"):nullptr;
 long long next=1000000; long long ev=0; size_t last=0;
 auto scan=[&](int type,long long a,long long b){ // all windows [c,c+K) intersecting [a,b]
   for(long long c=a-K+1;c<=b;c++){ unsigned long long bits=0; for(int j=0;j<K;j++) bits=bits*2+tape[c+j];
     unsigned long long key; long long off=pos-c;
     if(off>=0&&off<K) key=(bits<<12)|((unsigned long long)(off+1)<<5)|(st<<2)|type;
     else { key=(bits<<12)|((unsigned long long)(off<0?62:63)<<5); if(dump && S.insert(key).second) fprintf(dump,"%c %llx\n", off<0?'R':'L', bits); continue; }
     S.insert(key);} };
 for(long long t=0;t<N;t++){ int r=tape[pos]; if(NX[st][r]<0){printf("HALT\n");break;}
   tape[pos]=W[st][r]; pos+=MV[st][r]; st=NX[st][r]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
   bool e=false;
   if(dir>0){ if(pos>ext)ext=pos; else if(pos<ext-H){e=true;dir=-1;ext=pos;} }
   else { if(pos<ext)ext=pos; else if(pos>ext+H){e=true;dir=1;ext=pos;} }
   if(e){ ev++; int type=dir>0?1:0; scan(type,min(lo,plo)-1,max(hi,phi)+1); plo=lo;phi=hi; lo=hi=pos; }
   if(t+1==next){ printf("%lld steps %lld events %zu kgrams (+%zu)\n",t+1,ev,S.size(),S.size()-last); fflush(stdout); last=S.size(); next*=2; }
 }
if(dump) fclose(dump);
 printf("END events %lld kgrams %zu\n",ev,S.size());
}
