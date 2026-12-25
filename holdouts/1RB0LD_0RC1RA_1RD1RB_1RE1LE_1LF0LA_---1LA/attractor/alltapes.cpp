// Exhaustive: every right part to depth D behind each real 8-cell shape, cells chosen when first read; halts by (left extensions k, cells read f).
// Build: g++ -O2 -o alltapes alltapes.cpp ; run: ./alltapes 33 PART (PART 0..3)
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U;typedef unsigned long long u64;typedef long long ll;
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
int wr[6][2],mv[6][2],nx[6][2];int n,D,part;map<pair<int,int>,ll> H;ll leaf=0,ek=0;const int O=60;vector<string> ex;char st0;int maxk=0;
void rec(u64 o,U t,int f,int p,int s,int lo,int len0){ 
  while(p<O+f){ if(p<lo){lo=p;if(p<2)return;}
    int r=(int)(t>>p&1);if(nx[s][r]<0){H[{O-lo,f}]++;if(1){maxk=O-lo;string e(1,st0);for(int j=0;j<f;j++)e+='0'+(o>>j&1);ex.push_back(to_string(O-lo)+" "+e);}return;}
    if(!wr[s][r])t&=~((U)1<<p);else t|=(U)1<<p; p+=mv[s][r];s=nx[s][r];}
  if(f>=D){leaf++;ek+=O-lo;return;} rec(o,t,f+1,p,s,lo,0);rec(o|1ull<<f,t|(U)1<<(O+f),f+1,p,s,lo,0);}
int main(int c,char**v){n=8;D=atoi(v[1]);part=atoi(v[2]);set<pair<int,u64>>S;
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*q=T[s]+3*r;wr[s][r]=q[0]-'0';mv[s][r]=q[1]=='R'?1:-1;nx[s][r]=q[0]=='-'?-1:q[2]-'A';}
 for(string z:{"B00010100","B00111110","B00010101","B00111111","E01110010","E01101010","E00101001","E00100101","E00101011","E01110111","E00101111","E01111111"}){u64 x=0;for(int j=0;j<8;j++)x|=(u64)(z[1+j]-'0')<<j;S.insert({z[0]-'A',x});}
 int i=0;for(auto&k:S)if(i++%4==part){st0='A'+k.first;rec(k.second,(U)k.second<<O,n,O,k.first,O,0);}
 printf("part %d leaves %lld mean ext %.2f halts:",part,leaf,(double)ek/leaf);for(auto&h:H)printf(" k%d/f%d:%lld",h.first.first,h.first.second,h.second);puts("");for(size_t j=0;j<ex.size();j++)puts(ex[j].c_str());
}
