// Quantum Monte Carlo (stochastic series expansion, directed loops) for hard-core lattice bosons,
// K = sum over bonds [-(b*b+h.c.) + 2D n n] - mu N, on a torus A x B x C; coherence G(r) = <b*_0 b_r> at equal time.
// usage: sse A B C D mu/z beta seconds seed OUTFILE      output: one line per site r, 24 batch means of G(r)
// Built: cc -O2 -o sse sse.c -lm
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
static uint64_t s[2]; static inline uint64_t nx(){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double U(){return (nx()>>11)*0x1.0p-53;} static inline int R(int n){return (int)(((nx()>>32)*(uint64_t)n)>>32);}
#define MV 1800
static int A[3],V,Nb,z,bi[4*MV],bj[4*MV],nb0[6]; static short *df; static int sp[MV];
static int M,n,*op,*lk,*vp; static unsigned char *st; static double w[4],P[16][4][4]; static double vis[MV],vis0[MV]; 
static double WT(int c){int a=c&1,b=c>>1&1,d=c>>2&1,e=c>>3&1; if(a==d&&b==e) return w[a+2*b]; if(a!=b&&d==b&&e==a) return 1; return 0;}
int main(int ac,char**av){ for(int i=0;i<3;i++)A[i]=atoi(av[1+i]); double D=atof(av[4]),mh=atof(av[5]),be=atof(av[6]),T=atof(av[7]); s[0]=atoi(av[8])*2654435761u+1;s[1]=88172645463325252ull; for(int i=0;i<50;i++)nx();
 V=A[0]*A[1]*A[2]; 
 #define ID(a,b,c) ((((a)%A[0]+A[0])%A[0])+A[0]*((((b)%A[1]+A[1])%A[1])+A[1]*(((c)%A[2]+A[2])%A[2])))
 int ax=0; for(int k=0;k<V;k++){int a=k%A[0],b=k/A[0]%A[1],c=k/A[0]/A[1]; int q[3]={ID(a+1,b,c),ID(a,b+1,c),ID(a,b,c+1)}; for(int e=0;e<3;e++){ if(A[e]==1)continue; if(A[e]==2){int co=e==0?a:e==1?b:c; if(co)continue;} bi[Nb]=k;bj[Nb++]=q[e];}}
 z=2*Nb/V; for(int e=0;e<Nb;e++){ if(bi[e]==0)nb0[ax++]=bj[e]; else if(bj[e]==0)nb0[ax++]=bi[e]; }
 df=malloc(2*V*V); for(int i=0;i<V;i++)for(int j=0;j<V;j++) df[i*V+j]=ID(i%A[0]-j%A[0],i/A[0]%A[1]-j/A[0]%A[1],i/A[0]/A[1]-j/A[0]/A[1]);
 double C0=.25, m1=mh, m2=2*mh-2*D; double lo=fmin(0,fmin(m1,m2)); C0-=lo; w[0]=C0;w[1]=w[2]=C0+m1;w[3]=C0+m2;
 for(int c=0;c<16;c++)for(int l=0;l<4;l++){double W0=WT(c),S=0,q[4]; if(W0<=0)continue; for(int k=0;k<4;k++){q[k]=k==l?W0:WT(c^(1<<l)^(1<<k)); S+=q[k];} double t=0,p[4]; for(int k=0;k<4;k++)if(k!=l){p[k]=q[k]/fmax(S-W0,S-q[k]);t+=p[k];} p[l]=1-t; double cu=0; for(int k=0;k<4;k++){cu+=p[k];P[c][l][k]=cu;} P[c][l][3]=2;}
 int MX=(int)(be*Nb*(C0+fmax(0,fmax(m1,m2))+1)*1.5)+500; op=calloc(MX,4);lk=malloc(16*MX);vp=malloc(4*MX);st=malloc(MX); M=(int)(be*Nb*C0*.6)+50; for(int i=0;i<V;i++)sp[i]=U()<.5+.25*(mh-D>0?1:-1)*(fabs(mh-D)>.01);
 int *fi=malloc(4*V),*la=malloc(4*V); int nl=20; double t0=clock(),tt; long sw=0; int eq=1,B=0; double acc=0; 
 enum{NB=24}; static double b_[NB][8],bC[NB][MV],bG[NB][MV]; double tb=0; long nw=0,cnt=0; double sr=0,so=0,sn=0,sN2=0;
 while(1){ // diagonal update
  double pr=be*Nb; for(int p=0;p<M;p++){int o=op[p]; if(!o){int b=R(Nb);double a=pr*w[sp[bi[b]]+2*sp[bj[b]]]; if(U()*(M-n)<a){op[p]=2*b+1;n++;}} else if(o&1){int b=o>>1;double a=pr*w[sp[bi[b]]+2*sp[bj[b]]]; if(U()*a<M-n+1){op[p]=0;n--;}} else {int b=(o>>1)-1; sp[bi[b]]^=1;sp[bj[b]]^=1;}}
  if(eq&&n*1.25+20>M){M=n*1.25+40; if(M>=MX){puts("M too large");return 1;}}
  for(int i=0;i<V;i++)fi[i]=la[i]=-1; // vertices, legs 0,1 below (i,j), 2,3 above; st = 4 bits
  {int *q=sp; for(int p=0;p<M;p++){int o=op[p]; if(!o)continue; int b=(o&1)?o>>1:(o>>1)-1,i=bi[b],j=bj[b]; int a=q[i],c=q[j],d=a,e=c; if(!(o&1)){d=c;e=a;q[i]=d;q[j]=e;} st[p]=a|c<<1|d<<2|e<<3; int S[2]={i,j}; for(int k=0;k<2;k++){int x=S[k]; if(la[x]>=0){lk[4*p+k]=la[x];lk[la[x]]=4*p+k;} else fi[x]=4*p+k; la[x]=4*p+2+k;}}}
  for(int x=0;x<V;x++) if(fi[x]>=0){lk[fi[x]]=la[x];lk[la[x]]=fi[x];}
  long len=0; for(int L=0;L<nl;L++){ int j=R(V),p0=R(M),up=nx()>>63; if(fi[j]<0)continue; // tail: site j, gap p0 (after op p0)
   int p=p0,v; if(up){do{p=p+1==M?0:p+1;}while(!op[p]||(bi[(op[p]-1)>>1]!=j&&bj[(op[p]-1)>>1]!=j)); v=4*p+(bi[(op[p]-1)>>1]==j?0:1); vis[0]+=(p-p0+M-1)%M+1;}
   else {while(!op[p]||(bi[(op[p]-1)>>1]!=j&&bj[(op[p]-1)>>1]!=j)) p=p?p-1:M-1; v=4*p+(bi[(op[p]-1)>>1]==j?2:3); vis[0]+=(p0-p+M)%M+1;}
   nw++; while(1){ int q=v>>2,l=v&3,c=st[q]; double u=U(),*Q=P[c][l]; int k=0; while(u>=Q[k])k++; st[q]=c=(k==l)?c:c^(1<<l)^(1<<k); len++;
     if(k!=l){int b=(op[q]-1)>>1; op[q]=2*b+(((c&3)==(c>>2))?1:2);}
     int y=lk[4*q+k],q2=y>>2,b=(op[q]-1)>>1,x=(k&1)?bj[b]:bi[b]; // segment of site x between q and q2
     int g=k>=2?(q2-q+M)%M:(q-q2+M)%M; if(!g)g=M; int h=k>=2?(p0-q+M)%M:(q-1-p0+M)%M; int dd=df[x*V+j];
     if(h<g){ if(x==j){vis[0]+=h+1;break;} vis0[dd]+=1; vis[dd]+=1;} vis[dd]+=g; v=y; } }
  for(int x=0;x<V;x++){ if(fi[x]>=0){int y=fi[x];sp[x]=st[y>>2]>>(y&3)&1;} else sp[x]=nx()>>63; }
  sw++; if(eq){nl=(int)(nl*fmin(2,fmax(.5,2.*n/(len+1))))+1; if(nl>100000)nl=100000;}
  else {int N=0; for(int x=0;x<V;x++)N+=sp[x]; sr+=N;sN2+=(double)N*N;sn+=n;int of=0; for(int p=0;p<M;p++)of+=op[p]&&!(op[p]&1); so+=of;cnt++;}
  tt=(clock()-t0)/CLOCKS_PER_SEC; if(eq&&tt>T*.12&&sw>200){eq=0;tb=tt;memset(vis,0,sizeof vis);memset(vis0,0,sizeof vis0);nw=cnt=0;sr=so=sn=sN2=0;}
  else if(!eq&&tt-tb>T*.88/NB){ double *q=b_[B]; q[0]=sr/cnt/V;q[1]=so/cnt/be/Nb/2;q[2]=D!=0?(C0+2*mh*q[0]+2*q[1]-sn/cnt/be/Nb)/(2*D):0;q[3]=sN2/cnt-sr/cnt*(sr/cnt); for(int x=0;x<V;x++){bC[B][x]=vis[x]/nw*be/(2.*(M+1));bG[B][x]=.5*vis0[x]/nw;} bG[B][0]=q[0]; B++; tb=tt;memset(vis,0,sizeof vis);memset(vis0,0,sizeof vis0);nw=cnt=0;sr=so=sn=sN2=0; if(B==NB)break;}
 }
 FILE*o=fopen(av[9],"w"); double rh=0,n0=0; for(int B=0;B<NB;B++){double t=0;for(int x=0;x<V;x++)t+=bG[B][x]; n0+=t/V/NB; rh+=bG[B][0]/NB;}
 fprintf(o,"# %d %d %d D %g mu/z %g beta %g seconds %g seed %s\n",A[0],A[1],A[2],D,mh,be,T,av[8]);
 for(int x=0;x<V;x++){fprintf(o,"%d %d %d",x%A[0],x/A[0]%A[1],x/A[0]/A[1]); for(int B=0;B<NB;B++)fprintf(o," %.6f",bG[B][x]); fprintf(o,"\n");} fclose(o);
 printf("%dx%dx%d D=%g mu/z=%g beta=%g: %ld sweeps, density %.5f, condensate density %.5f\n",A[0],A[1],A[2],D,mh,be,sw,rh,n0); return 0;}
