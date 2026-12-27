#include <bits/stdc++.h>
using namespace std;typedef vector<char> W;
static vector<int> rett(W w,int LB,int VM){int v=0;vector<int> R(VM+1,99);int need=1,mn=0,ep=0;bool ev0=w.back();const int PAD=14;W x;for(int i=0;i<PAD;i++){x.push_back(1);x.push_back(1);x.push_back(0);}x.insert(x.end(),w.begin(),w.end());w=x;int base=v-PAD;
 auto lev=[&](){size_t i=0;int k=0;while(i+2<w.size()&&w[i]&&w[i+1]&&!w[i+2]){i+=3;k++;}if(i+3==w.size()&&w[i]&&w[i+1]&&!w[i+2])k++;return base+k;};
 for(int it=0;it<100000;it++){int l=lev();mn=min(mn,l);if(!w.back()&&it>0){ep++;while(need<=VM&&l>=need){R[need]=mn-need>=LB?ep:99;need++;}if(need>VM)return R;}if(w.size()>6000){for(;need<=VM;need++)R[need]=mn-need>=LB?ep:99;return R;}
  if(!w.back()){W o={1,1};char b=1;for(char c:w){b^=c;o.push_back(b);}o.push_back(b);w.swap(o);continue;}
  int n=w.size(),i=n-1,j;while(true){while(i>=0&&w[i])i--;j=i;while(i>=0&&!w[i])i--;if(i<0)return R;if((j-i)&1)break;}
  // ones run ending at i
  if(j==n-3){int a=i;while(a>=0&&w[a])a--;int m=i-a;W o(w.begin(),w.begin()+a+1);o.insert(o.end(),(j-i)+2*m,0);o.push_back(1);o.push_back(1);w.swap(o);continue;}
  W o(w.begin(),w.begin()+i);o.insert(o.end(),j-i+2,0);char b=0;for(int k=j+2;k<n;k++){b^=w[k];o.push_back(b);}o.push_back(b);w.swap(o);}
 return R;}

int main(int c,char**v){int part=atoi(v[1]),LB=atoi(v[2]),VM=-LB,nl=atoi(v[3]),m=atoi(v[4]);mt19937 R(part);map<int,int> H;auto go=[&](const string&s){if(s.empty()||s.compare(0,3,"110")==0)return;if(s.back()=='1'&&(s.size()<2||s[s.size()-2]=='0'))return;W w;for(char x:s)w.push_back(x-'0');auto r=rett(w,LB,VM);H[r[1]]++;printf("%s",s.c_str());for(int i=1;i<=VM;i++)printf(" %d",r[i]);puts("");};
 for(int n=1;n<=nl;n++)for(int x=part;x<(1<<n);x+=4){string s;for(int i=0;i<n;i++)s+=char('0'+(x>>i&1));go(s);}
 ifstream f("poolx");vector<string> P;int k;string s;while(f>>k>>s)if(s.size()<80)P.push_back(s);for(int i=0;i<m;i++)go(P[R()%P.size()]);
 vector<string> B={"0","1","10","100","1000","110","1100","1110","11111010","1111","10000","0","0","00"};
 for(int i=0;i<m;i++){string s;int k=1+R()%6;for(int i=0;i<k;i++){if(R()%3==0){int m=R()%8;for(int j=0;j<m;j++)s+=char('0'+(R()%3==0));}else{auto&b=B[R()%B.size()];int m=1+R()%(R()%2?12:4);while(m--)s+=b;}}s+=(vector<string>{"100","11","0","1"})[R()%4];go(s);}
 for(auto&p:H)fprintf(stderr,"%d:%d ",p.first,p.second);}
