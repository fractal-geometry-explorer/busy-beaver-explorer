// Classify sweep turns: at the visited edge or inside the tape; report interior-turn context stats.
#include <bits/stdc++.h>
using namespace std;
int W[8][2],MV[8][2],NX[8][2];
void parse(const string&s){int st=0;for(size_t p=0;p<s.size();){if(s[p]=='_'){p++;continue;}
 for(int r=0;r<2;r++){string t=s.substr(p,3);p+=3;if(t[2]=='-'){W[st][r]=1;MV[st][r]=1;NX[st][r]=-1;}else{W[st][r]=t[0]-'0';MV[st][r]=t[1]=='R'?1:-1;NX[st][r]=t[2]-'A';}}st++;}}
int main(int argc,char**argv){string tm=argv[1];long long N=atoll(argv[2]);int H=atoi(argv[3]);parse(tm);
 const int SZ=1<<25; vector<unsigned char> tape(SZ,0); long long pos=SZ/2,lo=pos,hi=pos; int st=0;
 int dir=1; long long ext=pos; long long lastT=0; long long lastLo=pos,lastHi=pos;
 long long edgeR=0,inR=0,edgeL=0,inL=0; map<string,long long> ctxR,ctxL; vector<long long> innerdistR, innerdistL;
 long long t; long long extLo=pos,extHi=pos; // visited extents at time of ext
 for(t=0;t<N;t++){int r=tape[pos];if(NX[st][r]<0){printf("HALT at %lld\n",t);break;}
  tape[pos]=W[st][r];pos+=MV[st][r];st=NX[st][r]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
  if(dir>0){ if(pos>ext){ext=pos; extHi=hi;} else if(pos<ext-H){ // right turn at ext
      long long d=extHi-ext; if(d<=1) edgeR++; else {inR++; innerdistR.push_back(d);} dir=-1; ext=pos; extLo=lo;}}
  else { if(pos<ext){ext=pos; extLo=lo;} else if(pos>ext+H){ long long d=ext-extLo; if(d<=1) edgeL++; else {inL++; innerdistL.push_back(d);} dir=1; ext=pos; extHi=hi;}}
 }
 auto med=[](vector<long long>v){if(v.empty())return 0LL;sort(v.begin(),v.end());return v[v.size()/2];};
 printf("right turns: at edge %lld inside %lld (median depth %lld)  left turns: at edge %lld inside %lld (median depth %lld)  width %lld\n",edgeR,inR,med(innerdistR),edgeL,inL,med(innerdistL),hi-lo);
}
