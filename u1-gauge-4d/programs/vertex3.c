/* Program 3 for condition (V), flows |o|<=M, axes sorted. args: al2 al P0 l1 l2 l3 d11 d12 d13 d22 d23 d33 e11 .. e33 thr
   prints every vertex with v+log k! < thr (v = right side minus left side of (V) without log H); the rest is safe since H>=k! */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define M 9
double al2,al,P0,l[4],d[4][4],e[4][4];
static inline int cl(int r){r=abs(r);return r>3?3:r;}
int main(int c,char**v){int k=1;al2=strtod(v[k++],0);al=strtod(v[k++],0);P0=strtod(v[k++],0);for(int i=1;i<4;i++)l[i]=strtod(v[k++],0);
 for(int w=0;w<2;w++)for(int i=1;i<4;i++)for(int j=i;j<4;j++){double x=strtod(v[k++],0);if(w)e[i][j]=e[j][i]=x;else d[i][j]=d[j][i]=x;} double thr=strtod(v[k++],0);
 static int a[400][2];int n=0;for(int x=-M;x<=M;x++)for(int y=x;y<=M;y++){a[n][0]=x;a[n][1]=y;n++;}
 static double g[400],T[400][400];for(int i=0;i<n;i++){g[i]=0;for(int t=0;t<2;t++){int r=abs(a[i][t]);if(r)g[i]+=.5*(al2*r*r+6*l[cl(r)]-P0*r-lgamma(r+1.));}g[i]-=.5*al*(a[i][0]+a[i][1])*(double)(a[i][0]+a[i][1]);
  for(int j=0;j<n;j++){double s=0;for(int p=0;p<2;p++)for(int q=0;q<2;q++){int x=a[i][p],y=a[j][q];if(x*y<0)s+=d[cl(x)][cl(y)];if(x*y>0)s-=e[cl(x)][cl(y)];}T[i][j]=s;}}
 long cnt=0;double mn=1e9; for(int i=0;i<n;i++)for(int j=i;j<n;j++)for(int p=j;p<n;p++){int s=a[i][0]+a[i][1]+a[j][0]+a[j][1]+a[p][0]+a[p][1]; if(s>2*M||s<-2*M)continue; double h=g[i]+g[j]+g[p]+T[i][j]+T[i][p]+T[j][p];
  for(int x=a[p][0];x<=M;x++){int y=-s-x;if(y<x||y>M)continue;int q=(x+M)*(2*M+1)-(x+M)*(x+M-1)/2+(y-x);if(q<p)continue; if(a[q][0]!=x||a[q][1]!=y){printf("INDEX BUG\n");return 1;}
   int K=0;int z[4]={i,j,p,q};for(int t=0;t<4;t++)K+=abs(a[z[t]][0])+abs(a[z[t]][1]);K/=2;if(!K)continue;cnt++;double w=h+g[q]+T[i][q]+T[j][q]+T[p][q]; double u=w+lgamma(K+1.);
   if(u<thr){printf("low %a",w);for(int t=0;t<4;t++)printf(" %d %d",a[z[t]][0],a[z[t]][1]);printf("\n");}else if(u<mn)mn=u;}}
 printf("count %ld min_other %.6e\n",cnt,mn);return 0;}
