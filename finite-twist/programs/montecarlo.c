// montecarlo.c: quantum Monte Carlo (stochastic series expansion, loop updates) for H=-sum_b hop_b, all N, mu=0, cube L^3. Comparison only, no part of any proof.
// Vertex operator 1+hop_b: every allowed matrix element is 1; each entrance leg has exactly two exits, each taken with probability 1/2.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s0=88172645463325252ULL,s1=1181783497276652981ULL;
static inline uint64_t rn(){uint64_t a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
static inline double ru(){return (rn()>>11)*(1.0/9007199254740992.0);}
int main(int c,char**v){int L=atoi(v[1]);double T=atof(v[2]);int eq=atoi(v[3]),ms=atoi(v[4]);int V=L*L*L,B=3*V;double be=1/T;
 int*bi=malloc(4*B),*bj=malloc(4*B),*bd=malloc(4*B);char*sp=malloc(V);int nb=0;
 for(int x=0;x<L;x++)for(int y=0;y<L;y++)for(int z=0;z<L;z++){int i=x+L*(y+L*z);int n[3]={(x+1)%L+L*(y+L*z),x+L*((y+1)%L+L*z),x+L*(y+L*((z+1)%L))};for(int d=0;d<3;d++){bi[nb]=i;bj[nb]=n[d];bd[nb++]=d;}sp[i]=(x+y+z)&1;}
 int M=(int)(1.9*be*B)+50;int*op=calloc(M,4);int n=0;int*lk=malloc(16*(size_t)M),*first=malloc(4*V),*last=malloc(4*V);char*lg=malloc(4*(size_t)M);
 double se=0,sw=0,sw4=0,co[3]={0,0,0};int nblk=20;double bw[20]={0},be_[20]={0};int nl=4;long len=0,cnt=0;
 for(int sw_=0;sw_<eq+ms;sw_++){
  for(int p=0;p<M;p++){int o=op[p];if(!o){if(ru()*(M-n)<be*B){int b=rn()%B;op[p]=2*(b+1);n++;}}else if(!(o&1)){if(ru()*be*B<M-n+1){op[p]=0;n--;}}else{int b=o/2-1;sp[bi[b]]^=1;sp[bj[b]]^=1;}}
  if(n>=M-2){fprintf(stderr,"cut-off too small\n");return 1;}
  for(int i=0;i<V;i++)first[i]=last[i]=-1;
  for(int p=0;p<M;p++){int o=op[p];if(!o){continue;}int b=o/2-1,i=bi[b],j=bj[b];int q=4*p;lg[q]=sp[i];lg[q+1]=sp[j];if(o&1){sp[i]^=1;sp[j]^=1;}lg[q+2]=sp[i];lg[q+3]=sp[j];
   if(last[i]>=0){lk[last[i]]=q;lk[q]=last[i];}else first[i]=q;last[i]=q+2;if(last[j]>=0){lk[last[j]]=q+1;lk[q+1]=last[j];}else first[j]=q+1;last[j]=q+3;}
  for(int i=0;i<V;i++)if(first[i]>=0){lk[last[i]]=first[i];lk[first[i]]=last[i];}
  if(n)for(int l=0;l<nl;l++){int p;do p=rn()%M;while(!op[p]);int j0=4*p+(rn()&3),j=j0;
   for(;;){int q=j&~3,a=j&3;int same=q+(a^1),o1=q+(a^2),o2=q+(a^3);int ex[2],m=0;if(lg[same]!=lg[j])ex[m++]=same;if(lg[o1]==lg[j])ex[m++]=o1;if(lg[o2]==lg[j]&&m<2)ex[m++]=o2;
    int e=ex[rn()>>63];lg[j]^=1;lg[e]^=1;len++;if(e==j0)break;j=lk[e];if(j==j0)break;}cnt++;}
  for(int p=0;p<M;p++)if(op[p]){int q=4*p;op[p]=(op[p]&~1)|(lg[q]!=lg[q+2]);}
  for(int i=0;i<V;i++)if(first[i]>=0)sp[i]=lg[first[i]];else if(rn()&1)sp[i]^=1;
  if(sw_<eq&&sw_%20==19){double al=(double)len/cnt;nl=(int)(2.0*n/al)+1;if(nl>400)nl=400;len=cnt=0;}
  if(sw_>=eq){long w[3]={0,0,0};for(int p=0;p<M;p++)if(op[p]&1){int b=op[p]/2-1;w[bd[b]]+=lg[4*p]?1:-1;}
   double x=0;for(int d=0;d<3;d++){if(w[d]%L){fprintf(stderr,"winding\n");return 1;}double W=(double)w[d]/L;x+=W*W/3;co[0]+=cos(W)/3;co[1]+=cos(2*W)/3;co[2]+=cos(M_PI*W)/3;}
   int k=(long)(sw_-eq)*nblk/ms;bw[k]+=x;be_[k]+=n;se+=n;sw+=x;}}
 double e=se/ms*T/B-1,W2=sw/ms,vv=0,ve=0;for(int k=0;k<nblk;k++){double a=bw[k]*nblk/ms-W2;vv+=a*a;a=be_[k]*nblk/ms*T/B-1-e;ve+=a*a;}
 double er=sqrt(vv/(nblk*(nblk-1.0))),ee=sqrt(ve/(nblk*(nblk-1.0)));
 printf("L=%d T=%.3f eps=%.4f(%.4f) <W^2>=%.4f(%.4f) T<W^2>/2L=%.4f(%.4f)  -T ln<cos phi W>/(L phi^2): phi=1 %.4f, 2 %.4f, pi %.4f\n",L,T,e,ee,W2,er,T*W2/2/L,T*er/2/L,-T*log(co[0]/ms)/L,-T*log(co[1]/ms)/L/4,-T*log(co[2]/ms)/L/M_PI/M_PI);return 0;}
