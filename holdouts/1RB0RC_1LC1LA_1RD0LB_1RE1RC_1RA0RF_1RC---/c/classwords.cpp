// Random tapes made of the words S (gap 1), P (gaps 2 2) and Q (gaps 4 2) with S never directly before Q, run under the
// block law of lean/Law.lean from the two turns at the left end (a gap 1 in front of the head, C behind a block 2 or D behind a block 3): do any halt?
// usage: classwords SEED WORDS MAXLEN RULES     (each word list is run from both starts, for at most RULES rules)
#include <bits/stdc++.h>
using namespace std;static int L[4000000],G[4000000];
int run(char q,int o,const vector<int>&w,long bud){int nl=0,ng=0;const int INF=1<<29;for(int i=(int)w.size()-1;i>=0;i--)G[ng++]=w[i];int g=1,z=0;
 auto popl=[&]{return nl?L[--nl]:0;};auto popg=[&]{return ng?G[--ng]:INF;};auto pushg=[&](int x){if(x<INF/2)G[ng++]=x;};
 for(long k=1;k<=bud;k++){if(q=='B'){if(o>=3){o-=3;pushg(z+1);z=1;}else if(o==2){o=popl()+3;q='D';g=z;}else if(o==1){int b=popl();if(b){o=b-1;pushg(z+1);z=1;}else{o=popl()+3;q='D';g=z;}}else{int b=popl();if(b){o=b-1;pushg(z);z=1;}else{o=popl()+2;q='C';g=z;}}continue;}
  if(q=='F'){if(g==0)return k;o++;g--;q='C';continue;}
  int t=q=='C'?4:3;
  if(q=='C'&&g==0){q='B';z=1+popg();continue;}
  if(q=='C'&&g==1){o+=2;g=popg();continue;}
  if(q=='C'&&g==2){L[nl++]=o+2;o=0;q='F';g=popg();continue;}
  if(q=='C'&&g==3){L[nl++]=o+3;o=0;g=popg();continue;}
  if(q=='D'&&g==0){o++;q='C';g=popg();continue;}
  if(q=='D'&&g==1){L[nl++]=o+1;o=0;q='F';g=popg();continue;}
  if(q=='D'&&g==2){L[nl++]=o+2;o=0;q='C';g=popg();continue;}
  if(g>=INF/2){L[nl++]=o+t;o=0;z=INF;q='B';}
  else if(g==t){o+=t+1;z=popg();q='B';}else{L[nl++]=o+t;o=0;z=g-t-1;q='B';}
 }return 0;}
int main(int c,char**a){mt19937 g(atoi(a[1]));long n=atol(a[2]);int ml=atoi(a[3]);long bud=atol(a[4]);long h=0;string best(9999,'x');vector<double> pr;
 for(long j=0;j<n;j++){int l=g()%ml+1;string w;double ps=(g()%100)/100.,pq=(g()%100)/100.;char last=0;string s;while((int)s.size()<l){double u=(g()%10000)/1e4*(ps+pq+.6);char ch=u<ps?'S':u<ps+pq?'Q':'P';if(ch=='Q'&&last=='S')continue;s+=ch;last=ch;w+=ch=='S'?"1":ch=='P'?"22":"42";}
  if(g()%2)w="2"+w;vector<int>v;for(char ch:w)v.push_back(ch-'0');for(int k=0;k<2;k++){int r=run(k?'D':'C',k?3:2,v,bud);if(r){h++;if(w.size()<best.size()){best=w;printf("halt %c %s rules %d\n",k?'D':'C',w.c_str(),r);fflush(stdout);}}}}
 printf("seed %s words %ld maxlen %d rules %ld halts %ld\n",a[1],n,ml,bud,h);}
