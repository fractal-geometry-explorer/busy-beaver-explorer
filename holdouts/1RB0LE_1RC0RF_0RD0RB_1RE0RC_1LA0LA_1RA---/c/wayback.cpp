// The way back: state D runs right from two gaps of 400 zeros over K random blocks (10)^n 00 with n <= M, then a block of 3000 pairs.
// Counts the results: 1 halt, 0 the end reached, 3 the head came back to the far left end.  All cases if there are at most N, else N random ones.
// build: g++ -O2 -o wayback wayback.cpp
// usage: wayback KMAX M N       e.g. 16 3 1000000
#include <bits/stdc++.h>
using namespace std;static const char*T="1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---";
// left zeros run explicit; front gap big Z zeros
int run(const string&L,vector<long> bl,long lastbig){ // bl[0] nearest
 string l=L;vector<long>bs={100000000};if(lastbig)bs.push_back(lastbig);for(int i=bl.size()-1;i>=0;i--)bs.push_back(bl[i]);vector<char>f;int q=3;
 for(long s=0;s<20000000;s++){
   if(f.empty()){long&n=bs.back();
    if(q==3){if(bs.size()==1)return 0;if(n>0){l+=string(2*n-2,'0')+"1110";bs.pop_back();continue;}}
    if(q==2){int x=0;if(l.size()){x=l.back()-48;l.pop_back();}f.push_back(x);q=0;if(bs.size()==1){n+=2;continue;}long&m=bs[bs.size()-2];
      if(m>0){m--;n++;}else if(bs.size()==2){long t=n;bs.pop_back();bs.back()=t;}else{long t=n+2+bs[bs.size()-3];bs.pop_back();bs.pop_back();bs.back()=t;}continue;}
    if(n>0){n--;f.push_back(0);f.push_back(1);}else if(bs.size()>1){bs.pop_back();f.push_back(0);f.push_back(0);}else return 2;}
   if(q==0&&f.back()==1&&f.size()>=9&&l.size()>4&&l.compare(l.size()-4,4,"1110")==0){size_t i=0;while(i+2<f.size()&&f[i]==0&&f[i+1]==1){bs.back()++;i+=2;}
     if(i)f.erase(f.begin(),f.begin()+i);
     while(f.size()>=3&&f[0]==0&&f[1]==0){bs.push_back(0);i=2;while(i+2<f.size()&&f[i]==0&&f[i+1]==1){bs.back()++;i+=2;}f.erase(f.begin(),f.begin()+i);}}
   if(l.empty())return 3; // reached the far left: not local
   int x=f.back(),k=6*q+3*x;if(T[k]=='-')return 1;f.pop_back();q=T[k+2]-65;if(T[k+1]=='R')l+=T[k];else{f.push_back(T[k]-48);int y=0;if(l.size()){y=l.back()-48;l.pop_back();}f.push_back(y);}
 }return 4;}
int main(int c,char**v){int kmax=atoi(v[1]),M=atoi(v[2]);long R=atol(v[3]);mt19937_64 g(5);
 for(int k=1;k<=kmax;k++){double tot=pow(M+1,k);bool ex=tot<=R;long N=ex?(long)tot:R;map<int,long> C;int shown=0;
  for(long t=0;t<N;t++){vector<long> b;long y=t;for(int i=0;i<k;i++){b.push_back(ex?y%(M+1):g()%(M+1));y/=M+1;}
   int r=run(string(400,'0')+"1110"+string(400,'0')+"1110",b,3000);C[r]++;if(r==1&&shown++<3){printf("  halt:");for(long z:b)printf(" %ld",z);puts("");}}
  printf("k %d %s %ld:",k,ex?"all":"random",N);for(auto&x:C)printf(" %d:%ld",x.first,x.second);puts("");fflush(stdout);}}
