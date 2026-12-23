/* The pairs {u,v} on 3x2x2 (differing on the straight triple only) that are not joined in two stages in the cubes (paths.c): exact distance by a two-sided
   search in the whole box. If u or v is frozen on the box, one exchange first (best edge). Box sites: layer l=0..2, square 0-1-2-3-0, index 4l+i. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
typedef unsigned char u8; typedef unsigned int u32;
static int nm[16], mv[16][4]; static const int J[4]={-1,0,0,1}; static int E[20][2],ne=0;
#define G(c,i) (((c)>>(2*(i)))&3)
static void init(void){int upP[4]={1,3,-1,-1},upQ[4]={2,-1,3,-1},dnP[4]={-1,0,-1,1},dnQ[4]={-1,-1,0,2};
 for(int a=0;a<4;a++)for(int b=0;b<4;b++){int k=a+4*b;nm[k]=0;int t[4][2]={{upP[a],dnP[b]},{dnP[a],upP[b]},{upQ[a],dnQ[b]},{dnQ[a],upQ[b]}};
  for(int i=0;i<4;i++)if(t[i][0]>=0&&t[i][1]>=0)mv[k][nm[k]++]=t[i][0]+4*t[i][1];}
 for(int l=0;l<3;l++)for(int i=0;i<4;i++){E[ne][0]=4*l+i;E[ne++][1]=4*l+(i+1)%4;} for(int l=0;l<2;l++)for(int i=0;i<4;i++){E[ne][0]=4*l+i;E[ne++][1]=4*l+4+i;}}
static u32 setp(u32 c,int a,int b,int n){return (c&~(3u<<(2*a))&~(3u<<(2*b)))|((u32)(n&3)<<(2*a))|((u32)(n>>2)<<(2*b));}
static int frz(u32 c){for(int e=0;e<ne;e++)if(G(c,E[e][0])+G(c,E[e][1])!=3||G(c,E[e][0])==0||G(c,E[e][0])==3)return 0;return 1;}
static u8*mark; static u32*q1,*q2; static long maxn=0;
static int bidist(u32 u,u32 v,int cap){ if(u==v)return 0; long h1=0,t1=0,h2=0,t2=0;q1[t1++]=u;q2[t2++]=v;mark[u]|=1;mark[v]|=2;int d=0,res=255;
 while(d<cap&&res==255){ d++; int side=(t1-h1<=t2-h2); u32*q=side?q1:q2; long*h=side?&h1:&h2,*t=side?&t1:&t2; long end=*t; int me=side?1:2,ot=3-me; if(*h==end)break;
  while(*h<end&&res==255){u32 c=q[(*h)++];for(int e=0;e<ne&&res==255;e++){int a=E[e][0],b=E[e][1],k=G(c,a)+4*G(c,b);for(int i=0;i<nm[k];i++){u32 n=setp(c,a,b,mv[k][i]);if(mark[n]&ot){res=d;break;}if(!(mark[n]&me)){mark[n]|=me;q[(*t)++]=n;}}}}}
 for(long i=0;i<t1;i++)mark[q1[i]]=0;for(long i=0;i<t2;i++)mark[q2[i]]=0; if(t1+t2>maxn)maxn=t1+t2; return res;}
static int cubefrz(u32 c,int l){ /* cube of layers l,l+1 */ for(int e=0;e<ne;e++){int a=E[e][0],b=E[e][1];if(a/4<l||a/4>l+1||b/4<l||b/4>l+1)continue;if(G(c,a)+G(c,b)!=3||G(c,a)==0||G(c,a)==3)return 0;}return 1;}
int main(int argc,char**argv){init();mark=calloc(1<<24,1);q1=malloc(4L<<24);q2=malloc(4L<<24); int worst=0,wf=0;long n=0,nf=0,skipped=0;
 for(u32 u=0;u<(1u<<24);u++){ int fu1=cubefrz(u,0),fu2=cubefrz(u,1); if(!fu1&&!fu2)continue; /* if no cube is frozen for u and for v, paths.c applies; pairs are listed from the member with a frozen cube */
  int a=G(u,0),b=G(u,4),c=G(u,8);
  for(int a1=0;a1<4;a1++)for(int b1=0;b1<4;b1++)for(int c1=0;c1<4;c1++){ if(J[a1]+J[b1]+J[c1]!=J[a]+J[b]+J[c]||((((a1==2)+(b1==2)+(c1==2))^((a==2)+(b==2)+(c==2)))&1))continue; u32 v=(u&~3u&~(3u<<8)&~(3u<<16))|a1|(b1<<8)|(c1<<16); if(v==u)continue;
   if(frz(v)){skipped++;continue;} 
   if(frz(u)){int best=255;for(int e=0;e<ne;e++){int k=G(u,E[e][1])+4*G(u,E[e][0]);u32 w=setp(u,E[e][0],E[e][1],k);int d=bidist(w,v,14);if(d+1<best)best=d+1;}nf++;if(best>wf)wf=best;continue;}
   int d=bidist(u,v,16);n++;if(d>worst){worst=d;printf("new worst %d: u=%u v=%u\n",d,u,v);fflush(stdout);}}}
 if(argc>1){FILE*f=fopen(argv[1],"rb");unsigned w[2];long m=0,m2=0;int wo=0;while(fread(w,4,2,f)==2){m++;if(frz(w[0])||frz(w[1])){m2++;continue;}int d=bidist(w[0],w[1],16);if(d>wo)wo=d;}
  printf("pairs of the list of paths.c: %ld, of these frozen %ld, largest exact distance of the others %d hops\n",m,m2,wo);}
 struct rusage ru;getrusage(RUSAGE_SELF,&ru);
 printf("3x2x2, u with a frozen cube but not frozen: %ld ordered pairs, largest distance %d hops; frozen u: %ld pairs, at most %d letters with one exchange (skipped, counted from the other side: %ld); largest search %ld\n(max rss %.0f MB)\nRESULT paths %s\n",n,worst,nf,wf,skipped,maxn,ru.ru_maxrss/1048576.0,(worst<=10&&wf<=3)?"OK":"FAIL");return !(worst<=10&&wf<=3);}
