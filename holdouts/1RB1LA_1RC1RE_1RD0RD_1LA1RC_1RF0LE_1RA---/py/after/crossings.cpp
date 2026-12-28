// Tests cell by cell what lean/GrownLevels.lean proves (`Hands`): the last two words of a digit that has become a stock let more packets through.
//   python3 erased_runs.py levels all.txt mcerts.txt fcerts.txt > levels.txt
//   g++ -O2 -o crossings crossings.cpp && ./crossings levels.txt 60 3000 60
// Behind each new level stands its string S and then a made-up counter of eight digits with K, 4K, 16K words u, and 4K words for the others.  After t packets (100 to T) this tape is put behind two words u and the marker
// with digit 0, 1, 2 or 3, as a conversion leaves them.  The last window of the conversion must come back, and then J packets that cross the stock.
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef vector<char> Tape; // the cells left of the window, the nearest one last
const string uL="110101",pk="1000111110",cA="11111110000",Z12="000000000000",tl="1010101";
// Runs the machine until it leaves the window r to the right: the state, or 1 (left end), 2 (halt), 3 (too long).
int run(Tape&L,const string&r,char q){
  static const char*tm[6][2]={{"1RB","1LA"},{"1RC","1RE"},{"1RD","0RD"},{"1LA","1RC"},{"1RF","0LE"},{"1RA","---"}};
  Tape R(r.rbegin(),r.rend());
  for(long long n=0;!R.empty();n++){
    if(n>20000000000LL)return 3;
    const char*a=tm[q-'A'][R.back()-'0'];
    if(a[0]=='-')return 2;
    R.pop_back();
    if(a[1]=='R')L.push_back(a[0]);
    else{R.push_back(a[0]);if(L.empty())return 1;R.push_back(L.back());L.pop_back();}
    q=a[2];
  }
  return q;
}
void put(Tape&L,const string&s){for(size_t i=s.size();i--;)L.push_back(s[i]);}
bool take(Tape&L,const string&s){
  if(L.size()<s.size())return false;
  for(size_t i=0;i<s.size();i++)if(L[L.size()-1-i]!=s[i])return false;
  L.resize(L.size()-s.size());return true;
}
int main(int c,char**v){
  if(c<5){puts("crossings levels.txt K T J");return 1;}
  ifstream f(v[1]);int K=atoi(v[2]),T=atoi(v[3]),J=atoi(v[4]);string line;long all=0,bad=0;
  while(getline(f,line)){
    stringstream ss(line);string gap,S,m[4];ss>>gap>>S;for(auto&x:m)ss>>x;
    Tape X;
    for(int i=7;i>=0;i--){put(X,m[0]);for(int j=0;j<K*(i==0?1:i==2?16:4);j++)put(X,uL);}
    put(X,S);
    int tests=0,fails=0,t=0;
    for(;t<=T;t++){
      if(t>=100&&(t<140||t%(T/40)==0))for(int i=0;i<4;i++){
        Tape Y=X;put(Y,m[i]);put(Y,uL+uL);tests++;
        bool ok=run(Y,Z12,'D')=='D';
        for(int j=0;ok&&j<J;j++)ok=run(Y,cA,'A')=='C'&&take(Y,tl);
        fails+=!ok;
      }
      if(!take(X,uL)||run(X,pk,'E')!='D'){printf("gap %s: packet %d does not come back\n",gap.c_str(),t);break;}
    }
    printf("gap %s, string of %zu cells: %d tests, %d fail\n",gap.c_str(),S.size(),tests,fails);fflush(stdout);
    all+=tests;bad+=fails;
  }
  printf("%ld tests, %ld fail\n",all,bad);
}
