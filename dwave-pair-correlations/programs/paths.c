/* Exact path lengths in the folded basis. Letters 0,t,s,2 = 0,1,2,3 (charges -1,0,0,1). 
   Part 1: 2x2x2 cube: largest number of hops between two configurations u,v of equal charge and parity, both not frozen, that differ
   (a) anywhere, (b) only on an edge, (c) only on a bent triple; the same with one exchange first if u is frozen.
   Part 2: 3x2x2 box, layers A,F,C: u,v differ only on the straight triple (site 0 of each layer): upper bound by at most two or three stages in the cubes (A,F),(F,C). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
typedef unsigned char u8; typedef unsigned short u16;
static int nm[16], mv[16][4];                         /* moves of a pair of contents (x + 4 y) */
static const int J[4]={-1,0,0,1};
static void init(void){ int upP[4]={1,3,-1,-1}, upQ[4]={2,-1,3,-1}, dnP[4]={-1,0,-1,1}, dnQ[4]={-1,-1,0,2};
 for(int a=0;a<4;a++)for(int b=0;b<4;b++){int k=a+4*b;nm[k]=0; int t[4][2]={{upP[a],dnP[b]},{dnP[a],upP[b]},{upQ[a],dnQ[b]},{dnQ[a],upQ[b]}};
  for(int i=0;i<4;i++)if(t[i][0]>=0&&t[i][1]>=0)mv[k][nm[k]++]=t[i][0]+4*t[i][1];}}
/* cube sites: F layer 0..3, C layer 4..7; square 0-1-2-3-0 */
static int E[12][2]={{0,1},{1,2},{2,3},{3,0},{4,5},{5,6},{6,7},{7,4},{0,4},{1,5},{2,6},{3,7}};
#define G(c,i) (((c)>>(2*(i)))&3)
static int frozen(int c){for(int e=0;e<12;e++){int a=G(c,E[e][0]),b=G(c,E[e][1]);if(!((a==1&&b==2)||(a==2&&b==1)))return 0;}return 1;}
static u8 *T; static u8 dist[65536]; static u16 q[65536];
int main(int argc,char**argv){ FILE*fo=argc>1?fopen(argv[1],"wb"):0; init(); T=malloc(65536L*1024); memset(T,255,65536L*1024);
 int dall=0,dedge=0,dbent=0,dfull=0; long classes=0; int fz[2],nf=0; static u8 seen[65536];
 int fzedge=0,fzbent=0;
 for(int u=0;u<65536;u++){ memset(dist,255,65536); int h=0,t=0; q[t++]=u; dist[u]=0; if(!seen[u])classes++;
  while(h<t){int c=q[h++]; seen[c]=1; for(int e=0;e<12;e++){int a=E[e][0],b=E[e][1],k=G(c,a)+4*G(c,b);
    for(int i=0;i<nm[k];i++){int n=mv[k][i]; int d=(c&~(3<<(2*a))&~(3<<(2*b)))|((n&3)<<(2*a))|((n>>2)<<(2*b)); if(dist[d]==255){dist[d]=dist[c]+1;q[t++]=d;}}}}
  if(dist[q[t-1]]>dall)dall=dist[q[t-1]];
  if(frozen(u))fz[nf++]=u;
  /* differ only on edge (0,4) ; only on bent triple 1,0,4 (corner 0) */
  for(int x=0;x<4;x++)for(int y=0;y<4;y++)for(int z=0;z<4;z++){int v=(u&~3&~(3<<8)&~(3<<2))|x|(y<<8)|(z<<2);
    int cu=J[G(u,0)]+J[G(u,4)]+J[G(u,1)],cv=J[x]+J[y]+J[z],pu=(G(u,0)==2)+(G(u,4)==2)+(G(u,1)==2),pv=(x==2)+(y==2)+(z==2);
    if(cu!=cv||((pu^pv)&1)||v==u)continue; if(frozen(u)||frozen(v))continue;
    if(dist[v]==255){printf("UNREACHABLE %d %d\n",u,v);return 1;}
    if(dist[v]>dbent)dbent=dist[v]; if(z==G(u,1)&&dist[v]>dedge)dedge=dist[v];}
  /* table: v=(F1,C') with C' differing from C only at site 4 */
  for(int F1=0;F1<256;F1++)for(int c=0;c<4;c++){int v=F1|((u>>8&~3)|c)<<8; T[(long)u*1024+F1*4+c]=dist[v];}
 }
 /* frozen start: one exchange on the best edge, then hops */
 for(int f=0;f<nf;f++){int u=fz[f]; static u8 best[65536]; memset(best,255,65536);
  for(int e=0;e<12;e++){int a=E[e][0],b=E[e][1]; int w=(u&~(3<<(2*a))&~(3<<(2*b)))|(G(u,b)<<(2*a))|(G(u,a)<<(2*b)); memset(dist,255,65536); int h=0,t=0;q[t++]=w;dist[w]=0;
   while(h<t){int c=q[h++];for(int e2=0;e2<12;e2++){int a2=E[e2][0],b2=E[e2][1],k=G(c,a2)+4*G(c,b2);for(int i=0;i<nm[k];i++){int n=mv[k][i];int d=(c&~(3<<(2*a2))&~(3<<(2*b2)))|((n&3)<<(2*a2))|((n>>2)<<(2*b2));if(dist[d]==255){dist[d]=dist[c]+1;q[t++]=d;}}}}
   for(int c=0;c<65536;c++)if(dist[c]<255&&dist[c]+1<best[c])best[c]=dist[c]+1;}
  for(int x=0;x<4;x++)for(int y=0;y<4;y++)for(int z=0;z<4;z++){int v=(u&~3&~(3<<8)&~(3<<2))|x|(y<<8)|(z<<2);
    int cu=J[G(u,0)]+J[G(u,4)]+J[G(u,1)],cv=J[x]+J[y]+J[z],pu=(G(u,0)==2)+(G(u,4)==2)+(G(u,1)==2),pv=(x==2)+(y==2)+(z==2);
    if(cu!=cv||((pu^pv)&1)||v==u)continue; if(best[v]>fzbent)fzbent=best[v]; if(z==G(u,1)&&best[v]>fzedge)fzedge=best[v];}
 }
 printf("cube: classes %ld, frozen %d, diameter of the large classes %d hops; u,v differ on an edge: %d hops, on a bent triple: %d hops; from a frozen start, exchange included: edge %d, bent triple %d letters\n",classes,nf,dall,dedge,dbent,fzedge,fzbent);
 /* Part 2 */
 int two=0; long bad=0,pairs=0; int three=0; long hist[64]={0};
 for(int F=0;F<256;F++)for(int A=0;A<256;A++)for(int C=0;C<256;C++){
  /* u: sites 0 of layers: a,b,c */
  int a=A&3,b=F&3,c=C&3,ch=J[a]+J[b]+J[c],pa=((a==2)+(b==2)+(c==2))&1;
  for(int a1=0;a1<4;a1++)for(int b1=0;b1<4;b1++)for(int c1=0;c1<4;c1++){ if(J[a1]+J[b1]+J[c1]!=ch||((((a1==2)+(b1==2)+(c1==2))^pa)&1))continue; if(a1==a&&b1==b&&c1==c)continue;
   if(a1*16+b1*4+c1<a*16+b*4+c)continue; /* symmetric */
   int F2=(F&~3)|b1,A2=(A&~3)|a1,C2=(C&~3)|c1,best=255;
   const u8*p=T+(long)(F|C<<8)*1024+c1,*r=T+(long)(F|A<<8)*1024+a1;
   const u8*pp=T+(long)(F2|A2<<8)*1024+a,*rr=T+(long)(F2|C2<<8)*1024+c;   /* reversed second stages (hops are reversible) */
   for(int F1=0;F1<256;F1++){int s=p[F1*4]+pp[F1*4];if(s<best)best=s; s=r[F1*4]+rr[F1*4];if(s<best)best=s; }
   pairs++; if(best>=255){bad++; if(fo){unsigned w[2]={(unsigned)(A|F<<8|C<<16),(unsigned)(A2|F2<<8|C2<<16)}; fwrite(w,4,2,fo);} } else {if(best>two)two=best; hist[best]++;}
  }}
 printf("3x2x2, straight triple: %ld pairs {u,v}; joined in two stages: all but %ld, largest length %d\n",pairs,bad,two);
 for(int i=0;i<64;i++)if(hist[i])printf("%d:%ld ",i,hist[i]); printf("\n");
 if(fo)fclose(fo); struct rusage ru; getrusage(RUSAGE_SELF,&ru); printf("RESULT paths max rss %.0f MB\n",ru.ru_maxrss/1048576.0); return 0;}
