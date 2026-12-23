/* Second program for the path lengths (Lemma 3.3 and Section 7.2): shortest paths of hops between folded configurations. Written by another AI system, no code in common with paths.c, paths3.c.
   letters 0=O(-1) 1=t(0) 2=s(0) 3=T(+1). Hops on an edge: transposition of {O,t},{O,s},{t,T},{s,T}; OT->tt,ss ; TO->tt,ss ; tt,ss->OT,TO.
   (each is one operator P+P- or Q+Q-)                                                                         */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int NS, NE, E[40][2]; static uint32_t NC;
static int nb(uint32_t c, uint32_t *out){ int k=0;
  for(int e=0;e<NE;e++){int a=2*E[e][0],b=2*E[e][1];int x=(c>>a)&3,y=(c>>b)&3; uint32_t r=c&~((3u<<a)|(3u<<b));
    #define P(p,q) out[k++]=r|((uint32_t)(p)<<a)|((uint32_t)(q)<<b)
    if((x==0||x==3)&&(y==1||y==2)) P(y,x); else if((y==0||y==3)&&(x==1||x==2)) P(y,x);
    else if((x==0&&y==3)||(x==3&&y==0)){P(1,1);P(2,2);}
    else if(x==y&&(x==1||x==2)){P(0,3);P(3,0);} }
  return k;}
static void box(int X,int Y,int Z){NS=X*Y*Z;NE=0;NC=1u<<(2*NS);
  for(int z=0;z<Z;z++)for(int y=0;y<Y;y++)for(int x=0;x<X;x++){int s=x+X*(y+Y*z);
    if(x+1<X){E[NE][0]=s;E[NE++][1]=s+1;} if(y+1<Y){E[NE][0]=s;E[NE++][1]=s+X;} if(z+1<Z){E[NE][0]=s;E[NE++][1]=s+X*Y;}}}
static int chg(int l){return l==0?-1:l==3?1:0;}
static uint32_t *stamp; static uint16_t *oldm,*newm; static uint32_t ep=0; static uint32_t *q1,*q2; static uint32_t QM;
/* all pairs among src[0..n): level-synchronous balls; returns max distance, or 99 if > 2*maxd; frozen sources are left out by the caller */
static int allpairs(uint32_t*src,int n,int maxd){ if(n<2) return 0; ep++; static int D[16][16]; int left=n*(n-1)/2,best=0; for(int i=0;i<n;i++)for(int j=0;j<n;j++)D[i][j]=-1;
  uint32_t a=0,b; for(int i=0;i<n;i++){uint32_t c=src[i]; stamp[c]=ep; oldm[c]=1u<<i; newm[c]=0; q1[a++]=c;}
  static uint16_t *fm=NULL; /* bits that were new at the last level, per queue entry */ static uint16_t *f1=NULL,*f2=NULL; if(!f1){f1=malloc(QM*2);f2=malloc(QM*2);} (void)fm;
  for(uint32_t i=0;i<a;i++) f1[i]=1u<<i;
  uint32_t out[64];
  for(int d=1;d<=maxd&&left;d++){ b=0;
    for(uint32_t i=0;i<a;i++){int k=nb(q1[i],out); for(int j=0;j<k;j++){uint32_t c=out[j]; if(stamp[c]!=ep){stamp[c]=ep;oldm[c]=0;newm[c]=0;}
        uint16_t add=f1[i]&~oldm[c]&~newm[c]; if(add){ if(!newm[c]){ if(b>=QM){printf("queue\n");exit(1);} q2[b++]=c;} newm[c]|=add; }}}
    for(int pass=0;pass<2;pass++) for(uint32_t i=0;i<b;i++){uint32_t c=q2[i]; uint16_t nw=newm[c],od=pass?nw:oldm[c]; if(!od)continue;
        for(int x=0;x<n;x++) if(nw>>x&1) for(int y=0;y<n;y++) if(y!=x&&(od>>y&1)&&D[x][y]<0){D[x][y]=D[y][x]=2*d-(pass?0:1);left--; if(D[x][y]>best)best=D[x][y];}}
    for(uint32_t i=0;i<b;i++){uint32_t c=q2[i]; f2[i]=newm[c]; oldm[c]|=newm[c]; newm[c]=0;}
    uint32_t*t=q1;q1=q2;q2=t; uint16_t*u=f1;f1=f2;f2=u; a=b; }
  return left?99:best;}
static int frozen(uint32_t c,int X,int Y,int Z){ for(int f=0;f<2;f++){int ok=1; for(int z=0;z<Z&&ok;z++)for(int y=0;y<Y&&ok;y++)for(int x=0;x<X&&ok;x++){int s=x+X*(y+Y*z);
     int want=((x+y+z+f)&1)?1:2; if(((c>>(2*s))&3)!=(uint32_t)want) ok=0;} if(ok) return 1;} return 0;}
static long hist[100];
static int W[3],F[3],K=0;
static void run(const char*name,int X,int Y,int Z,int nx,int*xs,int sym){ box(X,Y,Z); memset(hist,0,sizeof hist); memset(stamp,0,4ul*NC); ep=0;
  int sp[16],ns=0; for(int s=0;s<NS;s++){int in=0;for(int i=0;i<nx;i++)in|=xs[i]==s; if(!in)sp[ns++]=s;}
  uint32_t nsp=1u<<(2*ns),nu=1u<<(2*nx); int worst=0; long groups=0,frz=0; int fw=0; 
  static const int R[4]={0,2,1,3},CC[4]={3,1,2,0};
  for(uint32_t k=0;k<nsp;k++){ uint32_t base=0; for(int i=0;i<ns;i++) base|=((k>>(2*i))&3)<<(2*sp[i]);
    if(sym){ /* keep only the least image under t<->s, O<->T, x->X-1-x, y<->z (these fix the straight line) */
      int skip=0; for(int g=1;g<16&&!skip;g++){uint32_t im=0; for(int z=0;z<Z;z++)for(int y=0;y<Y;y++)for(int x=0;x<X;x++){int s=x+X*(y+Y*z); int l=(base>>(2*s))&3; if(g&1)l=R[l]; if(g&2)l=CC[l]; int xx=g&4?X-1-x:x,yy=g&8?z:y,zz=g&8?y:z; im|=(uint32_t)l<<(2*(xx+X*(yy+Y*zz)));}
        /* clear X sites */ for(int i=0;i<nx;i++) im&=~(3u<<(2*xs[i])); if(im<base) skip=1;} if(skip) continue; }
    for(int c=-nx;c<=nx;c++)for(int p=0;p<2;p++){ uint32_t src[16]; int n=0; uint32_t fr=0; int hf=0; uint32_t all[16]; int na=0;
      for(uint32_t u=0;u<nu;u++){int cc=0,pp=0; uint32_t w=base; for(int i=0;i<nx;i++){int l=(u>>(2*i))&3; cc+=chg(l); pp^=(l==2); w|=(uint32_t)l<<(2*xs[i]);}
        if(cc!=c||pp!=p) continue; all[na++]=w; if(frozen(w,X,Y,Z)){fr=w;hf=1;} else src[n++]=w;}
      if(n>1){int d=allpairs(src,n,8); hist[d]++; groups++; if(d>worst)worst=d;}
      if(hf) for(int i=0;i<n;i++){ /* one exchange on any edge, then hops */ int best=99; for(int e=0;e<NE;e++){int a=2*E[e][0],b=2*E[e][1];int x=(fr>>a)&3,y=(fr>>b)&3; uint32_t g=(fr&~((3u<<a)|(3u<<b)))|((uint32_t)y<<a)|((uint32_t)x<<b);
          int d; if(g==src[i])d=0; else {uint32_t pr[2]={g,src[i]}; d=allpairs(pr,2,3);} if(d<best)best=d;} frz++; if(best>fw)fw=best; } } }
  printf("%s: groups %ld, largest number of hops %d; frozen partner cases %ld, one exchange + at most %d hops; histogram:",name,groups,worst,frz,fw); for(int i=0;i<100;i++) if(hist[i]) printf(" %d:%ld",i,hist[i]); printf("\n"); fflush(stdout); W[K]=worst; F[K++]=fw;}
int main(void){ QM=1u<<24; stamp=calloc(1u<<24,4); oldm=malloc(2ul<<24); newm=malloc(2ul<<24); q1=malloc(4ul*QM); q2=malloc(4ul*QM);
  /* Lemma 3.3 */ box(2,2,2); int *cls=malloc(4ul*NC); memset(cls,-1,4ul*NC); int nc=0; uint32_t out[64]; for(uint32_t s=0;s<NC;s++) if(cls[s]<0){uint32_t h=0,t=0;q1[t++]=s;cls[s]=nc;while(h<t){int k=nb(q1[h++],out);for(int j=0;j<k;j++)if(cls[out[j]]<0){cls[out[j]]=nc;q1[t++]=out[j];}}nc++;}
  int diam=0; unsigned char*dst=malloc(NC); for(uint32_t s=0;s<NC;s++){ /* only s minimal under t<->s and O<->T */ uint32_t a=0,b=0,c2=0; for(int i=0;i<8;i++){int l=(s>>(2*i))&3; int r=l==1?2:l==2?1:l; int m=l==0?3:l==3?0:l; int rm=r==0?3:r==3?0:r; a|=r<<(2*i);b|=m<<(2*i);c2|=rm<<(2*i);} if(a<s||b<s||c2<s) continue;
     memset(dst,255,NC); uint32_t h=0,t=0;q1[t++]=s;dst[s]=0; while(h<t){uint32_t c=q1[h++];int k=nb(c,out);for(int j=0;j<k;j++)if(dst[out[j]]==255){dst[out[j]]=dst[c]+1;q1[t++]=out[j];}} if(dst[q1[t-1]]>diam)diam=dst[q1[t-1]];}
  printf("cube: %d classes, largest distance %d\n",nc,diam); fflush(stdout);
  int e1[2]={0,1},e2[3]={0,1,2},e3[3]={0,1,2}; run("edge in 2x2x2",2,2,2,2,e1,0); run("bent triple in 2x2x2",2,2,2,3,e2,0); run("straight triple in 3x2x2",3,2,2,3,e3,1);
  int ok=nc==34&&diam==12&&W[0]<=6&&W[1]<=7&&W[2]<=10&&F[0]<=2&&F[1]<=2&&F[2]<=2; printf("RESULT paths_check %s\n",ok?"OK":"FAIL"); return !ok;}
