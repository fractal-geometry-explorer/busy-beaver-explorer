// Cycles of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- as in exactcycles.cpp, but with random remainders.
//
// At every cycle start everything from the first gap of 2^BITS or more zeros on is forgotten, and the main gap is set to a very long one with
// a random odd remainder mod 4.  So this follows the left part of the tape for as many cycles as wanted, in 64-bit numbers.
// With P2 > 0 a rare coincidence is forced: when the head fills a long gap, with probability P2 the block behind it (not the main one) is
// cut so that 0 to 8 pairs are left over; with probability P1 it is made too short.
// Prints the words before the first gap of 16 or more ("A words"), the words between such gaps ("islands"), and halts.
// build: g++ -O2 -o randomgaps randomgaps.cpp
// usage: randomgaps CYCLES EVERY SEED BITS P1 P2       e.g. 1000000 1000000000 5 28 0 0.1
#include <bits/stdc++.h>
using namespace std;
typedef long long Z;
static const char*T="1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---";
struct Item{signed char c;int g;};// c 0/1 cell; c=2: gap, index into pool
static vector<Z> pool;static vector<int> freeg;
static int newg(){if(freeg.size()){int i=freeg.back();freeg.pop_back();return i;}pool.emplace_back();return pool.size()-1;}
static vector<Item> l;static vector<char> f;static vector<Z> bs;
static inline int popc(){if(l.empty())return 0;Item&t=l.back();if(t.c<2){int c=t.c;l.pop_back();return c;}
  Z&z=pool[t.g];z-=1;if(z==0){freeg.push_back(t.g);l.pop_back();}return 0;}
static inline void push(int c){if(c==0&&l.size()&&l.back().c==2){pool[l.back().g]+=1;return;}l.push_back({(signed char)c,0});}
static void pushz(const Z&n){if(n==0)return;if(l.size()&&l.back().c==2){pool[l.back().g]+=n;return;}int i=newg();pool[i]=n;l.push_back({2,i});}
static string show(size_t lim=4000){string s;for(auto&x:l){if(x.c<2)s+=char('0'+x.c);else{Z&z=pool[x.g];s+=" 0^"+to_string(z)+" ";}}return s.substr(0,lim);}
static map<string,long>A0,IS;static long lastA,lastI;
int main(int c,char**v){
  long CY=atol(v[1]);mt19937_64 rg(atol(v[3]));long hl=0;const Z BIG=1LL<<atoi(v[4]);string st0;double p1=atof(v[5]),p2=atof(v[6]);long ev=0;long every=c>2?atol(v[2]):1;
  for(char x:string("110001110000011101110001110111011101110001110000000111000000011100000000000000000000000000000000000000000000000000000001110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111"))push(x-48);
  Z K=99;long folds=0,merges=0,emp=0;long minm=1000,small=0;map<long,long> H;size_t mb=0;
  for(long cy=5;cy<CY;cy++){
    if(cy%every==0||cy<20){size_t ng=0;for(auto&x:l)ng+=x.c==2;printf("C %ld K %s gaps %zu cells %zu merges %ld folds %ld",cy,"*",ng,l.size(),merges,folds);printf(" m:");for(auto&h:H)printf(" %ld:%ld",h.first,h.second);if(cy<60||every>100)printf(" | %s",show(700).c_str());puts("");fflush(stdout);}
    // forget everything from the first gap >= BIG on; the main gap is long, with a random odd remainder
    for(size_t i=0;i<l.size();i++)if(l[i].c==2&&pool[l[i].g]>=BIG){for(size_t j=i;j<l.size();j++)if(l[j].c==2)freeg.push_back(l[j].g);l.resize(i);break;}
    K=(BIG<<4)+1+2*(rg()&1);st0=show(1500);
    { string cur;bool first=true;for(auto&x:l){bool gap=x.c==2;if(gap){(first?A0:IS)[cur]++;if(first&&A0[cur]==1)lastA=cy;if(!first&&IS[cur]==1)lastI=cy;cur.clear();first=false;}else cur+=char(48+x.c);}
      if(!first){IS[cur]++;if(IS[cur]==1)lastI=cy;} }
    int r=(int)(K%4);
    for(int i=0;i<r;i++)push(0);for(int x:{1,0,1,1,1,0})push(x);
    bs.clear();bs.push_back(K-2-r);f.assign(1,1);int q=0;bool ok=false;
    for(long s=0;;s++){
      size_t L=l.size();
      if(q==0&&f.back()==1&&f.size()>0&&L>=7&&l[L-1].c==0&&l[L-2].c==1&&l[L-3].c==1&&l[L-4].c==1&&l[L-5].c==0&&l[L-6].c==1&&(l[L-7].c==2||f.size()>16)){
        if(f.size()>=3){size_t i=f.size()-1,b=0;while(i>=2&&f[i-1]==1&&f[i-2]==0){b++;i-=2;}
          if(i==0){bs.back()+=b;f.assign(1,1);}
          else if(f[i-1]==0&&f[i-2]==0){i-=2;size_t x=0,j=i;while(j>=2&&f[j-1]==1&&f[j-2]==0){x++;j-=2;}
            if(j==0){bs.back()+=x;bs.push_back(Z(b));f.assign(1,1);folds++;mb=max(mb,bs.size());}}}
        if(f.size()==1&&l[L-7].c==2){
          Z&g=pool[l[L-7].g];Z k=(g-1)/4;
          if(bs.size()>1){Z&m=bs[bs.size()-2];if(k>=4&&bs.size()>2){double u=(rg()%1000000)/1e6;if(u<p2){m=k+(long)(rg()%9);ev++;}else if(u<p2+p1)m=rg()%k;}if(m<k)k=m;m-=k;bs.back()+=3*k;}else bs.back()+=4*k;
          g-=4*k;
          // g>=1 still
        }
      }
      if(f.empty()){
        Z&n=bs.back();
        if(q==3){if(bs.size()==1){ok=true;break;}
          if(n>0){if(n<20){H[n]++;}pushz(2*n-2);push(1);push(1);push(1);push(0);bs.pop_back();continue;}else H[0]++;}
        if(q==2){f.push_back(popc());q=0;
          if(bs.size()==1){n+=2;continue;}
          Z&m=bs[bs.size()-2];
          if(m>0){m-=1;n+=1;}
          else if(bs.size()==2){Z t=n;bs.pop_back();bs.back()=t;emp++;}
          else{merges++;Z t=n+2+bs[bs.size()-3];bs.pop_back();bs.pop_back();bs.back()=t;}
          continue;}
        if(n>0){n-=1;f.push_back(0);f.push_back(1);}
        else if(bs.size()>1){bs.pop_back();f.push_back(0);f.push_back(0);}
        else{puts("STUCK");return 1;}
      }
      int x=f.back(),k=6*q+3*x;
      if(T[k]=='-'){hl++;if(hl<=5)printf("HALT cycle %ld r %d start %s\n",cy,r,st0.c_str());ok=false;break;}
      f.pop_back();q=T[k+2]-65;
      if(T[k+1]=='R')push(T[k]-48);else{f.push_back(T[k]-48);f.push_back(popc());}
      if(s>50000000){puts("LONG");puts(show().c_str());return 1;}
    }
    if(!ok){for(auto&x:l)if(x.c==2)freeg.push_back(x.g);l.clear();for(char x:string("110001110000011101110001110111011101110001110000000111000000011100000000000000000000000000000000000000000000000000000001110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111"))push(x-48);continue;}
    K=2*bs.back()+2;
    while(l.size()&&(l.back().c==0||l.back().c==2)){if(l.back().c==2){K+=pool[l.back().g];freeg.push_back(l.back().g);}else K+=1;l.pop_back();}
    // normalise: runs of zeros (cells and gaps) of 16 or more are one gap, shorter ones cells
    vector<Item> w;w.swap(l);
    for(size_t i=0;i<w.size();){
      if(w[i].c==1){l.push_back(w[i]);i++;continue;}
      size_t j=i;long z=0;int gi=-1;while(j<w.size()&&w[j].c!=1){if(w[j].c==0)z++;else if(gi<0)gi=w[j].g;else{pool[gi]+=pool[w[j].g];freeg.push_back(w[j].g);}j++;}
      if(gi>=0){pool[gi]+=z;if(pool[gi]<16){z=pool[gi];freeg.push_back(gi);gi=-1;}}
      if(gi>=0)l.push_back({2,gi});else if(z>=16){int g=newg();pool[g]=z;l.push_back({2,g});}else for(long y=0;y<z;y++)l.push_back({0,0});
      i=j;
    }
  }
  printf("A words %zu last new %ld; islands %zu last new %ld\n",A0.size(),lastA,IS.size(),lastI);{vector<pair<long,string>>v2;for(auto&x:IS)v2.push_back({x.second,x.first});sort(v2.rbegin(),v2.rend());for(size_t i=0;i<v2.size()&&i<60;i++)printf("  %ld %s\n",v2[i].first,v2[i].second.c_str());}printf("events %ld ",ev);printf("halts %ld in %ld cycles; ",hl,CY);printf("done; maxblocks %zu empties %ld merges %ld; small blocks:",mb,emp,merges);for(auto&h:H)printf(" %ld:%ld",h.first,h.second);puts("");
}
