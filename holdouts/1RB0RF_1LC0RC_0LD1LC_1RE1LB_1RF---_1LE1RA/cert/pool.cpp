#include <bits/stdc++.h>
using namespace std;
typedef vector<char> W; // 1 / 0, from the wall
int LB=-8;long NS=0;
// follow a word from level v: false if it goes below LB before it is back at level 0
static int lossf(W w){int v=0,mn=0;NS++;const int PAD=14;W x;for(int i=0;i<PAD;i++){x.push_back(1);x.push_back(1);x.push_back(0);}x.insert(x.end(),w.begin(),w.end());w=x;int base=v-PAD;
 auto lev=[&](){size_t i=0;int k=0;while(i+2<w.size()&&w[i]&&w[i+1]&&!w[i+2]){i+=3;k++;}if(i+3==w.size()&&w[i]&&w[i+1]&&!w[i+2])k++;return base+k;};
 bool fresh=false;for(int it=0;it<100000;it++){int l=lev();mn=min(mn,l);if(l>=0&&it>0&&(fresh=!w.back()))return mn;if(w.size()>4000)return mn;
  if(!w.back()){W o={1,1};char b=1;for(char c:w){b^=c;o.push_back(b);}o.push_back(b);w.swap(o);continue;}
  int n=w.size(),i=n-1,j;while(true){while(i>=0&&w[i])i--;j=i;while(i>=0&&!w[i])i--;if(i<0)return -99;if((j-i)&1)break;}
  // ones run ending at i
  if(j==n-3){int a=i;while(a>=0&&w[a])a--;int m=i-a;W o(w.begin(),w.begin()+a+1);o.insert(o.end(),(j-i)+2*m,0);o.push_back(1);o.push_back(1);w.swap(o);continue;}
  W o(w.begin(),w.begin()+i);o.insert(o.end(),j-i+2,0);char b=0;for(int k=j+2;k<n;k++){b^=w[k];o.push_back(b);}o.push_back(b);w.swap(o);}
 return mn;}

int main(int c,char**v){int part=atoi(v[1]);double T=atof(v[2]);mt19937 R(part+100);auto t0=time(0);
 set<string> S;map<int,int> H;auto tryw=[&](const string&s){if(s.size()>=3&&s.substr(0,3)=="110")return;if(s.empty())return;if(s.back()=='1'&&(s.size()<2||s[s.size()-2]=='0'))return;W w;for(char x:s)w.push_back(x-'0');int l=-lossf(w);H[l]++;if(l>=2&&S.insert(s).second)printf("%d %s\n",l,s.c_str());};
 for(int n=1;n<=19;n++)for(int x=part-1;x<(1<<n);x+=3){string s;for(int i=0;i<n;i++)s+=char('0'+(x>>i&1));tryw(s);if(time(0)-t0>T*0.6)break;}
 vector<string> B={"0","1","10","100","1000","110","1100","1110","11111010","1111","10000","0","0","00"};
 vector<string> good_;
 while(time(0)-t0<T){string s;int k=1+R()%6;for(int i=0;i<k;i++){if(R()%3==0){int m=R()%8;for(int j=0;j<m;j++)s+=char('0'+(R()%3==0));}else{auto&b=B[R()%B.size()];int m=1+R()%(R()%2?20:5);while(m--)s+=b;}}
  s+=(vector<string>{"100","11","0","1"})[R()%4];tryw(s);
  if(S.size()&&R()%2){auto it=S.lower_bound(s);if(it==S.end())it=S.begin();string q=*it;for(int m=1+R()%2;m--;){int p=R()%q.size();int o=R()%3;if(o==0)q[p]^=1;else if(o==1)q.insert(p,R()%2?"00":"0");else q.erase(p,1+R()%2);if(q.empty())break;}tryw(q);}}
 for(auto&p:H)fprintf(stderr,"%d:%d ",p.first,p.second);fprintf(stderr,"\n");}
