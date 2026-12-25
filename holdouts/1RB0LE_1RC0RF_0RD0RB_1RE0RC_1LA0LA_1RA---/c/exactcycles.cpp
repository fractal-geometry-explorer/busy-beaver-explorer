// The run of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- cycle by cycle, exact, with every long gap as one big number.
//
// Left of the head: cells, and gaps of 16 or more zeros as one number.  Right of it: a few cells f, then blocks
//   (10)^n 00 (10)^m1 00 (10)^m2 00 ... (10)^mk 1        (bs, front block last).
// The moves are those of lean/Walls.lean and lean/Short.lean: sweeps in a gap (`sweeps`), a used-up block joins its neighbours
// (`turn_join`), state D turns a block into zeros (`next_block`).  Everything else is run cell by cell.
// Starts at cycle 5 (step 3,194, `reach5` in lean/CycleMap.lean).  Prints K, the number of gaps and joins, and a histogram "m:" of the
// blocks of fewer than 20 pairs met by state D; stops at a halt.
// build: g++ -O2 -o exactcycles exactcycles.cpp -lgmpxx -lgmp      (Debian: libgmp-dev)
// usage: exactcycles LAST_CYCLE [EVERY]
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
typedef mpz_class Z;
static const char*T="1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---";
struct Item{signed char c;int g;};// c 0/1 cell; c=2: gap, index into pool
static vector<Z> pool;static vector<int> freeg;
static int newg(){if(freeg.size()){int i=freeg.back();freeg.pop_back();return i;}pool.emplace_back();return pool.size()-1;}
static vector<Item> l;static vector<char> f;static vector<Z> bs;
static inline int popc(){if(l.empty())return 0;Item&t=l.back();if(t.c<2){int c=t.c;l.pop_back();return c;}
  Z&z=pool[t.g];z-=1;if(z==0){freeg.push_back(t.g);l.pop_back();}return 0;}
static inline void push(int c){if(c==0&&l.size()&&l.back().c==2){pool[l.back().g]+=1;return;}l.push_back({(signed char)c,0});}
static void pushz(const Z&n){if(n==0)return;if(l.size()&&l.back().c==2){pool[l.back().g]+=n;return;}int i=newg();pool[i]=n;l.push_back({2,i});}
static string show(size_t lim=4000){string s;for(auto&x:l){if(x.c<2)s+=char('0'+x.c);else{Z&z=pool[x.g];s+=" 0^"+(z<1000000000?z.get_str():("2^"+to_string(mpz_sizeinbase(z.get_mpz_t(),2))))+" ";}}return s.substr(0,lim);}
int main(int c,char**v){
  long CY=atol(v[1]);long every=c>2?atol(v[2]):1;
  for(char x:string("1100011100011100010111011101110111"))push(x-48);
  Z K=99;long folds=0,merges=0,emp=0;long minm=1000,small=0;map<long,long> H;size_t mb=0;
  for(long cy=5;cy<CY;cy++){
    if(cy%every==0||cy<20){size_t ng=0;for(auto&x:l)ng+=x.c==2;printf("C %ld K %s gaps %zu cells %zu joins %ld folds %ld",cy,K<1000000000000000L?K.get_str().c_str():("2^"+to_string(mpz_sizeinbase(K.get_mpz_t(),2))).c_str(),ng,l.size(),merges,folds);printf(" m:");for(auto&h:H)printf(" %ld:%ld",h.first,h.second);if(cy<60||every>100)printf(" | %s",show(700).c_str());puts("");fflush(stdout);}
    int r=mpz_fdiv_ui(K.get_mpz_t(),4);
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
          if(bs.size()>1){Z&m=bs[bs.size()-2];if(m<k)k=m;m-=k;bs.back()+=3*k;}else bs.back()+=4*k;
          g-=4*k;
          // g>=1 still
        }
      }
      if(f.empty()){
        Z&n=bs.back();
        if(q==3){if(bs.size()==1){ok=true;break;}
          if(n>0){if(n<20){H[n.get_si()]++;}pushz(2*n-2);push(1);push(1);push(1);push(0);bs.pop_back();continue;}else H[0]++;}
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
      if(T[k]=='-'){printf("HALT in cycle %ld, K 2^%zu, left: ...%s right:",cy,mpz_sizeinbase(K.get_mpz_t(),2),show(3000).c_str());for(size_t i=f.size();i--;)putchar(48+f[i]);puts("");return 0;}
      f.pop_back();q=T[k+2]-65;
      if(T[k+1]=='R')push(T[k]-48);else{f.push_back(T[k]-48);f.push_back(popc());}
      if(s>50000000){puts("LONG");puts(show().c_str());return 1;}
    }
    K=2*bs.back()+2;
    while(l.size()&&(l.back().c==0||l.back().c==2)){if(l.back().c==2){K+=pool[l.back().g];freeg.push_back(l.back().g);}else K+=1;l.pop_back();}
    // normalise: runs of zeros (cells and gaps) of 16 or more are one gap, shorter ones cells
    vector<Item> w;w.swap(l);
    for(size_t i=0;i<w.size();){
      if(w[i].c==1){l.push_back(w[i]);i++;continue;}
      size_t j=i;long z=0;int gi=-1;while(j<w.size()&&w[j].c!=1){if(w[j].c==0)z++;else if(gi<0)gi=w[j].g;else{pool[gi]+=pool[w[j].g];freeg.push_back(w[j].g);}j++;}
      if(gi>=0){pool[gi]+=z;if(pool[gi]<16){z=pool[gi].get_si();freeg.push_back(gi);gi=-1;}}
      if(gi>=0)l.push_back({2,gi});else if(z>=16){int g=newg();pool[g]=z;l.push_back({2,g});}else for(long y=0;y<z;y++)l.push_back({0,0});
      i=j;
    }
  }
  printf("done; maxblocks %zu empties %ld joins %ld; small blocks:",mb,emp,merges);for(auto&h:H)printf(" %ld:%ld",h.first,h.second);puts("");
}
