// One cycle of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- on random words  A 0^G I1 0^g1 I2 0^g2 ...  with one of three real first words A,
// a first gap G of 61 to 459 zeros, up to 40 islands from the given list and odd gaps of at least GMIN zeros.  Counts the halts.
// build: g++ -O2 -o chains chains.cpp
// usage: chains WORDS SEED GMIN ISLAND [ISLAND ...]      e.g. 600000 1 3 111
#include <bits/stdc++.h>
using namespace std;static const char*T="1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---";
int runc(const string&w,long r){string l=w+string(r,'0')+"101110";vector<long>bs={100000000};vector<char>f={1};int q=0;
  for(long s=0;s<30000000;s++){
   if(f.empty()){long&n=bs.back();
    if(q==3){if(bs.size()==1)return 0;if(n>0){l+=string(2*n-2,'0')+"1110";bs.pop_back();continue;}}
    if(q==2){int x=0;if(l.size()){x=l.back()-48;l.pop_back();}f.push_back(x);q=0;if(bs.size()==1){n+=2;continue;}long&m=bs[bs.size()-2];
      if(m>0){m--;n++;}else if(bs.size()==2){long t=n;bs.pop_back();bs.back()=t;}else{long t=n+2+bs[bs.size()-3];bs.pop_back();bs.pop_back();bs.back()=t;}continue;}
    if(n>0){n--;f.push_back(0);f.push_back(1);}else if(bs.size()>1){bs.pop_back();f.push_back(0);f.push_back(0);}else return 2;}
   if(q==0&&f.back()==1&&f.size()>=9&&l.size()>4&&l.compare(l.size()-4,4,"1110")==0){size_t i=0;while(i+2<f.size()&&f[i]==0&&f[i+1]==1){bs.back()++;i+=2;}
     if(i)f.erase(f.begin(),f.begin()+i);
     while(f.size()>=3&&f[0]==0&&f[1]==0){bs.push_back(0);i=2;while(i+2<f.size()&&f[i]==0&&f[i+1]==1){bs.back()++;i+=2;}f.erase(f.begin(),f.begin()+i);}}
   if(q==0&&f.size()==1&&f[0]==1&&l.size()>12&&l.compare(l.size()-6,6,"101110")==0&&l.compare(l.size()-11,5,"00000")==0){
     size_t e=l.size()-6,b=e;while(b&&l[b-1]=='0')b--;long gz=e-b,kk=(gz-1)/4;
     if(b>0){if(bs.size()>1){long&m=bs[bs.size()-2];kk=min(kk,m);m-=kk;bs.back()+=3*kk;}else bs.back()+=4*kk;
       if(kk){l.resize(e-4*kk);l+="101110";}}}
   int x=f.back(),k=6*q+3*x;if(T[k]=='-')return 1;f.pop_back();q=T[k+2]-65;if(T[k+1]=='R')l+=T[k];else{f.push_back(T[k]-48);int y=0;if(l.size()){y=l.back()-48;l.pop_back();}f.push_back(y);}
  }return 3;}
int main(int c,char**v){long N=atol(v[1]);mt19937_64 g(atoi(v[2]));int g0=atoi(v[3]);vector<string> I(v+4,v+c);long h=0,sh=1<<30;string bs_;
 string A[]={"1100011100000111011100011101110111011100000111","11000111000111000001110111010111110111000001110111","110001110000011101110001110111011101110000011100000101110111"};
 for(long t=0;t<N;t++){string s;int k=1+g()%40;int m=g()%4;for(int i=0;i<k;i++){s+=I[g()%I.size()];if(i<k-1)s+=string(g0+2*(g()%(m==0?2:m==1?4:m==2?10:30)),'0');}
  int G=61+2*(g()%200);string w=A[g()%3]+string(G,'0')+s;long r=1+2*(g()&1);if(runc(w,r)==1){h++;if((long)s.size()<sh){sh=s.size();bs_="G"+to_string(G)+" r"+to_string(r)+" "+s;}}}
 printf("gaps>=%d",g0);for(auto&i:I)printf(" %s",i.c_str());printf(": %ld words, %ld halt; shortest %s\n",N,h,bs_.c_str());}
