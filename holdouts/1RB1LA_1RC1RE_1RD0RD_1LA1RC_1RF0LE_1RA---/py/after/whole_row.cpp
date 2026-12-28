/* The whole old row, gap by gap, from its first string K on.  (README, section "The whole old row, gap by gap".)

   g++ -O2 -o whole_row whole_row.cpp
   ./whole_row items.txt 4 1 > gaps.out        items.txt is the output of items.lean; 4: the block behind a gap has 2*4^4 words; 1: seed for the small differences in length

   Three things are shortened: a pattern that repeats more than 4 times is read 4 or 5 times (same parity); a run of more than 100 equal digits keeps its length mod 42; and blocks.
   In the real row the block of a digit is four times as long as the one before it.  Here this holds for the last few digits before the gap, 2*4^E words for the nearest one; blocks further left are short.
   ./whole_row items.txt 5 2 fronts | grep ^1 > fronts.txt      only the strings between a gap and the first long run left of it: kind of the run (1 or 10), string, number of gaps, first gap (for long_strings.lean)
   ./whole_row items.txt 5 1 exact > exact.out                  every block has the length 2*4^(j-1) + k - 1 of the real row, instead of random differences
   ./whole_row items.txt 5 1 strings | grep ^string > strings.txt   also the strings themselves, for the gaps with a long run (for erased_runs.py)
   ./whole_row items.txt 5 1 strings 8 | grep ^string > strings8.txt   the same strings, but with a block of 2*4^8 words behind the gap (270 MB); so the blocks further back are long too, as in the real row
   One line for each gap: number, place in the shortened row, what happens until the gap is full, cells of the string left of it, cells it leaves for the next gap.  Last line: the totals.
     no stock      the string goes on to the next gap
     A, B          a stock with one of the two slow rounds (11 words for 2 digits, 27 for 4)
     S             a stock with other rounds, described in the line before
     ?             a stock whose rounds do not repeat within 3000 packets; the line before says what they do
     full          the gap is full before the string is used up, so no stock */
#define NOMAIN
#include "gaps.cpp"

static vector<Seg> readRow(const char*file,int cap){
 // the two patterns, from the left; a stretch starts at the fourth and at the eleventh piece
 vector<Item>A=first(1).it,B=second(1).it;rotate(A.begin(),A.begin()+3,A.end());rotate(B.begin(),B.begin()+10,B.end());vector<Seg>row;ifstream f(file);string line;
 while(getline(f,line)){
  stringstream ss(line);S a,b,c,d,e;ss>>a;if(a=="stop")break;ss>>b>>c>>d>>e;if(a[0]!='i')continue;long place=atol(a.c_str()+2);
  if(c=="stockA"||c=="stockB"){ // rounds of an old stock with m words
   long m=atol(d.c_str()),first=c=="stockA"?20:40,r=m<first?0:(m-first)/(c=="stockA"?11:27);
   if(r>0)row.push_back({c=="stockA"?A:B,r>cap?cap+((r-cap)&1):r,place});}
  else if(c=="lev"||c=="ink")row.push_back({{{c=="lev",atol(d.c_str()+2),e.substr(e.find('=')+1)}},1,place});}
 reverse(row.begin(),row.end());
 vector<Seg>out;auto eq=[&](size_t x,size_t y){return row[x].it.size()==1&&row[x].it[0].lev&&row[y].it.size()==1&&row[y].it[0].lev&&row[x].it[0].k==row[y].it[0].k&&row[x].it[0].m==row[y].it[0].m;};
 for(size_t i=0;i<row.size();){size_t j=i+1;while(j<row.size()&&eq(i,j))j++;size_t n=j-i;if(n>100)n=42+n%42;for(size_t t=0;t<n;t++)out.push_back(row[i]);i=j;}
 return out;}

// blocks 40 + 2*(digit mod 100) words -> 2*4^(E - distance); last: digit index of the block behind the gap
static S scale(const S&s,int last,int E,mt19937&rng,bool&any){
 S o;size_t i=0;any=false;
 while(i<s.size()){
  size_t j=i;S w=s.compare(i,2,"10")==0?"10":"11";
  if(w=="10")while(s.compare(j,2,"10")==0)j+=2;else while(j<s.size()&&s[j]=='1')j++;
  if(w=="11"&&s[i]!='1'){o+=s[i++];continue;}
  long L=j-i;if(L<150){if(w=="10"){o+=s.substr(i,2);i+=2;}else{o+=s.substr(i,L);i=j;if(i<s.size())o+=s[i++];}continue;}
  any=true;int dist=int(lround(last-(L-(w=="11"?7:14)-240)/12.0))%100;if(dist<0)dist+=100;int e=max(0,E-dist);
  long words=(2L<<(2*e))+2*long(rng()%(e>2?40:4)),cells=max(L%12+12,L+6*(words-2*((L-240)/12+20)));
  for(long c=0;c<cells;c++)o+=w[c&1];
  i=j;}
 return o;}

// the same with the lengths of the real row: the j-th digit from the left of its row has a block of 2*4^(j-1) + k - 1 words, k: the words u in front of it
static S scaleExact(const S&s,int last,int E,bool&any){
 S o;size_t i=0;any=false;
 while(i<s.size()){
  size_t j=i;S w=s.compare(i,2,"10")==0?"10":"11";
  if(w=="10")while(s.compare(j,2,"10")==0)j+=2;else while(j<s.size()&&s[j]=='1')j++;
  if(w=="11"&&s[i]!='1'){o+=s[i++];continue;}
  long L=j-i;if(L<150){if(w=="10"){o+=s.substr(i,2);i+=2;}else{o+=s.substr(i,L);i=j;if(i<s.size())o+=s[i++];}continue;}
  any=true;long near=digits-((digits-last)%100+100)%100,want=w=="11"?7:8,room=w=="11"?6:12,digit=0,old=0,rest=99;
  for(long x=near;x>0&&x>near-100;x--){long n=40+((KD[x]+1)&1)+2*(x%100),r=L-6*n-want;if(r>=0&&r<=room&&r<rest){rest=r;digit=x;old=n;if(w=="11"&&r==0)break;}}
  if(!digit||(w=="11"&&rest)){fprintf(stderr,"no digit for a run of %ld cells\n",L);exit(1);}
  int e=E-int(near-digit);long words=max(1L,(e>=0?2L<<(2*e):0)+KD[digit]-1),cells=L+6*(words-old);if(e<0)cells=max(cells,12+(L&1));
  for(long c=0;c<cells;c++)o+=w[c&1];
  i=j;}
 return o;}

// the string in front of the first run of at least 260 cells
static bool front(const S&s,S&kind,S&f){
 for(size_t i=0;i+1<s.size();i++)for(int p=0;p<2;p++){S w=p?"11":"10";if(s.compare(i,2,w))continue;size_t j=i;while(s.compare(j,2,w)==0)j+=2;if(j-i>=260){kind=p?"1":"10";f=s.substr(0,i);return true;}}
 return false;}

int main(int argc,char**argv){
 if(argc<4){puts("usage: whole_row items.txt E seed [fronts|exact|strings]");return 1;}
 setvbuf(stdout,0,_IOLBF,0);int E=atoi(argv[2]);mt19937 rng(atoi(argv[3]));GROW=true;
 segs=readRow(argv[1],4);while(gs<segs.size()&&!(segs[gs].it.size()==1&&segs[gs].it[0].m==K1))gs++;
 digits=0;KD.assign(1,0);S R=sweep(),P=litP;map<S,int>total;S mode=argc>4?argv[4]:"";bool fr=mode=="fronts",ex=mode=="exact"||mode=="strings";map<pair<S,S>,pair<int,int>>fronts;double room=3*pow(4,E);unordered_map<S,pair<S,S>>memo; // room: packets until the gap is full
 for(int z=0;gs<segs.size();z++){
  size_t e=R.find('1');if(e==S::npos)break;R=R.substr(e);
  S st;int w,p;long nd;char c=cross_(4+e%4,R,st,w,p,nd);if(c){if(!fr)printf("the row ends here (%c)\n",c);break;}
  long zeros=R.find('1');bool any;int last=((zeros+10)/6-40)/2;S s=(ex?scaleExact(st,last,E,any):scale(st,last,E,rng,any))+P;if(mode=="strings"&&any){bool b;printf("string %d %s\n",z,argc>5?(scaleExact(st,last,atoi(argv[5]),b)+P).c_str():s.c_str());}if(any){S t,f;if(front(s,t,f)){auto&x=fronts.insert({{t,f},{0,z}}).first->second;x.first++;}}S key=st+"/"+P,kind,rest;auto it=memo.find(key);
  if(it!=memo.end()){kind=it->second.first;rest=it->second.second;}
  else{
   bool stock=true;
   if(any||P.size()>=3000){ // long: count the packets
    double n=0;int lev=0,k;S x=s,a,F;Req q;char t;kind="full";stock=false;
    while(n<=room){
     while((t=peel(x,&k,&a))){if(t=='l')lev++;else if(!lev){while(k--)rest+=uL;rest+=a;}}
     if(x.empty()){kind="no stock";break;}
     n+=pow(4,lev);char r=carry(x,F,q);if(r=='R')continue;if(r=='C')stock=true;else kind=S("not settled ")+r;break;}}
   if(stock){Fate f=settle(s);kind=f.kind=='0'?"no stock":S(1,f.kind);rest=f.P;}
   memo[key]={kind,rest};}
  if(!fr)printf("%d %zu %s %zu %zu\n",z,gs,kind.c_str(),s.size(),rest.size());total[kind]++;P=rest;}
 if(fr){for(auto&x:fronts)printf("%s %s %d %d\n",x.first.first.c_str(),x.first.second.c_str(),x.second.first,x.second.second);return 0;}
 printf("total:");for(auto&x:total)printf(" %s %d;",x.first.c_str(),x.second);puts("");}
