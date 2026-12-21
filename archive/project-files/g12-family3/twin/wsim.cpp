// word-level simulator of the 1RB1RF two-function calculus; iterates top map G(X)=0 V_B(X) on X (P prefix stripped)
#include <bits/stdc++.h>
using namespace std;
typedef string S;
struct Halt{const char*w;};
static inline char g(const S&s,size_t i){return i<s.size()?s[i]:'0';}
S VA(const S&s,size_t i);
S VB(const S&s,size_t i){
  char a=g(s,i),b=g(s,i+1),c=g(s,i+2);
  if(a=='0'){ if(b=='1') return "00"+(i+2<s.size()?s.substr(i+2):S());
    if(c=='0') return "011"+(i+3<s.size()?s.substr(i+3):S());
    return "011"+VA(s,i+3);}
  if(b=='0') return "11"+VB(s,i+2);
  if(c=='1') throw Halt{"B111"};
  S r=VA(s,i+3);
  if(g(r,0)=='0') return "1100"+VB(r,1);
  if(g(r,1)=='0') return "11011"+VA(r,2);
  throw Halt{"B110A11"};
}
S VA(const S&s,size_t i){
  char a=g(s,i),b=g(s,i+1),c=g(s,i+2);
  if(a=='0') return "0"+VB(s,i+1);
  if(b=='0') return "00"+VB(s,i+2);
  if(c=='0') return "011"+VA(s,i+3);
  throw Halt{"A111"};
}
static S trim(S s){ while(!s.empty()&&s.back()=='0') s.pop_back(); return s; }
int main(int argc,char**argv){
  S x; cin>>x; long R=atol(argv[1]); int k=0;
  regex C("^(?:0110|0010|1100)*0*$");
  for(long r=0;r<R;r++){
    try{ x=trim("0"+VB(x,0)); }catch(Halt h){ printf("HALT %s at r=%ld\n",h.w,r); return 1; }
    while(x.compare(0,5,"00110")==0){ x=x.substr(5); k++; }
    // stage A check
    S A=""; for(int u=0;u<12;u++) A+="0110"; A+="0011";
    if(x.compare(0,A.size(),A)==0){ S Y=x.substr(A.size()); bool okC=regex_match(Y,C)&&Y.compare(0,4,"1100")==0;
      printf("r=%ld k=%d A len=%zu Y1100C=%d Y=%.60s\n",r,k,Y.size(),(int)okC,Y.c_str()); fflush(stdout);}
  }
}
