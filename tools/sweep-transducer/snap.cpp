// Print the whole visited tape each time a turn on the chosen side is detected (hysteresis H).
// snap TM STEPS H SIDE(L|R)  ->  lines: step state headoffset tapebits
#include <bits/stdc++.h>
using namespace std;
int W[8][2],MV[8][2],NX[8][2];
void parse(const string&s){int st=0;for(size_t p=0;p<s.size();){if(s[p]=='_'){p++;continue;}
 for(int r=0;r<2;r++){string t=s.substr(p,3);p+=3;if(t[2]=='-'){W[st][r]=1;MV[st][r]=1;NX[st][r]=-1;}else{W[st][r]=t[0]-'0';MV[st][r]=t[1]=='R'?1:-1;NX[st][r]=t[2]-'A';}}st++;}}
int main(int argc,char**argv){string tm=argv[1];long long N=atoll(argv[2]);int H=atoi(argv[3]);char side=argv[4][0];parse(tm);
 const int SZ=1<<25; vector<char> tape(SZ,'0'); long long pos=SZ/2,lo=pos,hi=pos; int st=0,dir=1; long long ext=pos;
 for(long long t=0;t<N;t++){int r=tape[pos]-'0';if(NX[st][r]<0){printf("HALT %lld\n",t);return 0;}
  tape[pos]='0'+W[st][r];pos+=MV[st][r];st=NX[st][r];lo=min(lo,pos);hi=max(hi,pos);
  bool turn=false; char s=0;
  if(dir>0){ if(pos>ext)ext=pos; else if(pos<ext-H){turn=true;s='R';dir=-1;ext=pos;} }
  else { if(pos<ext)ext=pos; else if(pos>ext+H){turn=true;s='L';dir=1;ext=pos;} }
  if(turn&&s==side){ printf("%lld %c %lld ",t+1,'A'+st,pos-lo); fwrite(&tape[lo],1,hi-lo+1,stdout); putchar('\n'); }
 }}
