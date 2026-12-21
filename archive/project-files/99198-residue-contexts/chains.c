#include "/home/user/bbe/tools/c/tm.h"
/* chains N : run from blank N steps; at each E-chain start (state E reading 1, previous state not F),
   record c = run of ones ending at head going left, and context: prev state, 6 cells right of head. histogram */
#include <string.h>
typedef struct {char key[64]; long long n; long long cmin,cmax;} E_; E_ tab[5000]; int nt=0;
int main(int argc,char**argv){ tm_machine m; tm_parse("1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE",&m); long long N=atoll(argv[1]);
 tm_tape t; tm_tape_init(&t,1<<24); int st=0, prev=-1;
 for(long long k=0;k<N;k++){
   if(st==4 && tm_get(&t,t.head)==1 && prev!=5){
     long long c=0,p=t.head; while(tm_get(&t,p)==1){c++;p--;}
     char key[64]; int l=sprintf(key,"%c c%%3=%lld c%s r=",'A'+prev,c%3, c<=6?(char[]){'0'+c,0}:">6");
     for(int j=1;j<=6;j++) key[l++]='0'+tm_get(&t,t.head+j); key[l]=0;
     int i; for(i=0;i<nt;i++) if(!strcmp(tab[i].key,key)) break; if(i==nt){strcpy(tab[nt].key,key);tab[nt].n=0;tab[nt].cmin=1LL<<60;tab[nt].cmax=0;nt++;}
     tab[i].n++; if(c<tab[i].cmin)tab[i].cmin=c; if(c>tab[i].cmax)tab[i].cmax=c;
   }
   prev=st; if(!tm_step(&m,&t,&st)){printf("HALT\n");return 0;} }
 for(int i=0;i<nt;i++) printf("%-40s %12lld  c in [%lld,%lld]\n",tab[i].key,tab[i].n,tab[i].cmin,tab[i].cmax);
}
