/* Finite lemmas of Section 9, program 2.  cc -O2 -o lemmas_2 lemmas_2.c ; ./lemmas_2
   A hop y->x heals iff the occupation of the 10 sites next to x or y equals one fixed pattern, so joint possibility is pairwise agreement of patterns. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int E[6][2]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
int nm(int i,int j){int a=abs(i),b=abs(j),c=abs(i+j);return a>b?(a>c?a:c):(b>c?b:c);}
int md(int a){return ((a%3)+3)%3;}
void near(void){int id[7][7],k=0;memset(id,-1,sizeof id);for(int i=-2;i<=2;i++)for(int j=-2;j<=2;j++)if(nm(i,j)<=2)id[i+3][j+3]=k++;
 long viol=0,tight=0;for(int n=0;n<1<<19;n++){
#define B(i,j) (n>>id[(i)+3][(j)+3]&1)
  int F=0;for(int a=0;a<6;a++){int q=B(0,0)+B(E[a][0],E[a][1])+B(E[(a+1)%6][0],E[(a+1)%6][1])-1;F+=q*q;}
  if(!F)continue;int s2=0;for(int a=0;a<6;a++){int x=E[a][0],y=E[a][1];if(B(0,0)==B(x,y))continue;int bad=0;for(int c=0;c<6;c++)if(B(x,y)+B(x+E[c][0],y+E[c][1])+B(x+E[(c+1)%6][0],y+E[(c+1)%6][1])!=1)bad=1;s2+=bad?1:2;}
  if(3*s2>12*F)viol++;if(3*s2==12*F)tight++;}
 printf("RESULT near hops: windows with 3 share > 6 F: %ld, with equality: %ld\n",viol,tight);}
typedef struct{int v[3][2];}T; 
int td(T*t,int x,int y){int b=999;for(int k=0;k<3;k++){int d=nm(t->v[k][0]-x,t->v[k][1]-y);if(d<b)b=d;}return b;}
static T L[2000],P[2000];static int nl,np,mt[2000];static char vis[2000];static char ad[400][2000];
int aug(int u){for(int k=0;k<np;k++)if(ad[u][k]&&!vis[k]){vis[k]=1;if(mt[k]<0||aug(mt[k])){mt[k]=u;return 1;}}return 0;}
void match(int N){int worst=0;for(int i=1;i<=N;i++){nl=np=0;for(int x=-i-3;x<=i+3;x++)for(int y=-i-3;y<=i+3;y++)for(int s=1;s>=-1;s-=2){T t={{{x,y},{x+s,y},{x,y+s}}};int d=td(&t,0,0);if(d==i&&td(&t,0,1)==i+1)L[nl++]=t;if(d==i-1)P[np++]=t;}
  for(int u=0;u<nl;u++)for(int k=0;k<np;k++){int ok=1;for(int p=0;p<3;p++)if(td(&L[u],P[k].v[p][0],P[k].v[p][1])>1)ok=0;ad[u][k]=ok;}
  memset(mt,-1,sizeof mt);int m=0;for(int u=0;u<nl;u++){memset(vis,0,sizeof vis);m+=aug(u);}if(nl!=4*(i+1)||np!=6*(2*i-1))printf("size error\n");if(nl-m>worst)worst=nl-m;}
 printf("RESULT matching lemma: distances 1..%d, largest deficiency %d\n",N,worst);}
typedef struct{int y[2],x[2];}H;
int pat(H*h,int i,int j){ /* -1 free */ if(nm(i-h->x[0],j-h->x[1])>1&&nm(i-h->y[0],j-h->y[1])>1)return -1; if(i==h->x[0]&&j==h->x[1])return 0;if(i==h->y[0]&&j==h->y[1])return 1;return md(i-j)==md(h->x[0]-h->x[1]);}
int agree(H*a,H*b){for(int i=-9;i<=9;i++)for(int j=-9;j<=9;j++){int p=pat(a,i,j),q=pat(b,i,j);if(p>=0&&q>=0&&p!=q)return 0;}return 1;}
int has(T*t,int*p){for(int k=0;k<3;k++)if(t->v[k][0]==p[0]&&t->v[k][1]==p[1])return 1;return 0;}
int uses(H*h,T*t){return has(t,h->x)!=has(t,h->y);}
void heal(void){H h0={{0,0},{0,1}},O[200];T b[8];int nb=0,no=0;for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int s=1;s>=-1;s-=2){T t={{{x,y},{x+s,y},{x,y+s}}};if(uses(&h0,&t))b[nb++]=t;}
 for(int i=-7;i<=7;i++)for(int j=-7;j<=7;j++)for(int e=0;e<6;e++){H h={{i,j},{i+E[e][0],j+E[e][1]}};if(i==0&&j==0&&e==1)continue;int c=0;for(int k=0;k<8;k++)c|=uses(&h,&b[k]);if(c&&agree(&h0,&h))O[no++]=h;}
 long sets=0;int best=1<<30;for(int S=0;S<1<<no;S++){int ok=1;for(int a=0;a<no&&ok;a++)if(S>>a&1)for(int c=0;c<a&&ok;c++)if(S>>c&1)ok=agree(&O[a],&O[c]);if(!ok)continue;sets++;int v=0;for(int k=0;k<8;k++){int m=1;for(int a=0;a<no;a++)if(S>>a&1)m+=uses(&O[a],&b[k]);v+=2520/m;}if(v<best)best=v;}
 printf("RESULT healing hops: bad triangles %d, overlapping hops %d, joint sets %ld, smallest share %d/2520 (11/3 = 9240/2520)\n",nb,no,sets,best);}
int main(int c,char**v){near();match(c>1?atoi(v[1]):40);heal();return 0;}
