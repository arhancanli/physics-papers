/* kappa of Lemma 6.1, program 1.  cc -O2 -o kappa_1 kappa_1.c -lm ; ./kappa_1
   All 2^19 occupations of the 19 sites within distance 2 of u; share b_u^2/sum b_v^2; unseen b_v replaced by lower bounds. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int X[64],Y[64],ns=0; int gd(int x,int y){int z=x+y;int a=abs(x),b=abs(y),c=abs(z);int m=a>b?a:b;return m>c?m:c;}
int id(int x,int y){for(int i=0;i<ns;i++)if(X[i]==x&&Y[i]==y)return i;return -1;}
int main(int argc,char**argv){(void)argc;(void)argv;double p=2;
 X[0]=0;Y[0]=0;ns=1;for(int d=1;d<=2;d++)for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)if(gd(x,y)==d){X[ns]=x;Y[ns]=y;ns++;}
 int T[64][3],nt=0;for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++){int a=id(x,y),b=id(x+1,y),c=id(x,y+1),d=id(x+1,y-1);
  if(a>=0&&b>=0&&c>=0){T[nt][0]=a;T[nt][1]=b;T[nt][2]=c;nt++;} if(a>=0&&b>=0&&d>=0){T[nt][0]=a;T[nt][1]=b;T[nt][2]=d;nt++;}}
 int adj[24][24];for(int i=0;i<nt;i++)for(int j=0;j<nt;j++){adj[i][j]=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(T[i][a]==T[j][b])adj[i][j]=1;}
 int near[24][19];for(int i=0;i<nt;i++)for(int u=0;u<ns;u++){near[i][u]=0;for(int a=0;a<3;a++)if(gd(X[T[i][a]]-X[u],Y[T[i][a]]-Y[u])<=1)near[i][u]=1;}
 unsigned am[24];for(int i=0;i<nt;i++){am[i]=0;for(int j=0;j<nt;j++)if(adj[i][j])am[i]|=1u<<j;}
 unsigned at[19];for(int u=0;u<ns;u++){at[u]=0;for(int j=0;j<nt;j++)for(int a=0;a<3;a++)if(T[j][a]==u)at[u]|=1u<<j;}
 double g[7];for(int i=0;i<7;i++)g[i]=i?pow(i,p):0; double best[7]={0};unsigned bp[7]={0};
 for(unsigned c=0;c<(1u<<19);c++){int n[24];unsigned bad=0;for(int i=0;i<nt;i++){n[i]=((c>>T[i][0])&1)+((c>>T[i][1])&1)+((c>>T[i][2])&1);if(n[i]!=1)bad|=1u<<i;}
  unsigned comp=bad&at[0];if(!comp)continue;for(;;){unsigned q=comp;for(int i=0;i<nt;i++)if((comp>>i)&1)q|=am[i]&bad;if(q==comp)break;comp=q;}
  double G[19];int b0=0;for(int u=0;u<ns;u++){int b=__builtin_popcount(comp&at[u]);if(b==1)b=2;if((b&1)&&!((c>>u)&1))b++;G[u]=g[b];if(!u)b0=b;}
  double s=0;for(int i=0;i<nt;i++)if(n[i]==1||n[i]==2){double S=0;for(int u=0;u<ns;u++)if(near[i][u])S+=G[u];s+=G[0]/S;}
  double f=0;for(int i=0;i<nt;i++)if((comp&at[0])>>i&1)f+=(n[i]-1)*(n[i]-1);
  double k=3*s/f;if(k>best[b0]){best[b0]=k;bp[b0]=c;}}
 double mx=0;for(int b=2;b<7;b++)if(best[b]>mx)mx=best[b];printf("RESULT kappa = %.7f, 1527/140 = %.7f; by number of bad triangles at u: 2: %.4f 3: %.4f 4: %.4f 5: %.4f 6: %.4f\n",mx,1527/140.,best[2],best[3],best[4],best[5],best[6]);return mx>10.907143;}
