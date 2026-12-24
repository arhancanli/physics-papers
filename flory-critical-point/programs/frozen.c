/* Frozen ideal coils of two kinds. Coils = random walks of N sites on the torus (Z/L)^3; their number is Poisson with mean rho L^3/N.
   A contact is a pair of monomers of two different coils on neighbouring sites; w = number of contacts of two coils.
   Kinds: cluster algorithm for the Ising model with couplings chi*w/2, chi = 2*lambda/(6*rho*N); lambda = chi_F*N/2 (Flory: 1).
   Links: every contact is a link with probability q = lambda/(6*rho*N), so lambda = mean number of links per coil (gel point: 1).
   usage: frozen N L rho seed clouds sweeps lambda1 lambda2 ...      (illustration in floating point; no part of a proof) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s0,s1;
static uint64_t rn(void){uint64_t a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
static double ru(void){return (rn()>>11)*(1.0/9007199254740992.0);}
static int poisson(double m){int k=0;while(m>20){double q=exp(-20.),t=1;while((t*=ru())>q)k++;m-=20;}double q=exp(-m),t=1;while((t*=ru())>q)k++;return k;}
static int *uf;static int fnd(int a){while(uf[a]!=a){uf[a]=uf[uf[a]];a=uf[a];}return a;}
int main(int c,char**v){
  if(c<8)return 1;
  int N=atoi(v[1]),L=atoi(v[2]);double rho=atof(v[3]);s0=atoi(v[4])*7919ULL+12345;s1=88172645463325252ULL;for(int i=0;i<100;i++)rn();
  int clouds=atoi(v[5]),sw=atoi(v[6]);long V=(long)L*L*L;
  for(int cl=0;cl<clouds;cl++){
    int nc=poisson(rho*V/N);long M=(long)nc*N;int*pos=malloc(M*4),*cnt=calloc(V+1,4),*lst=malloc(M*4);
    for(int a=0;a<nc;a++){int x=rn()%L,y=rn()%L,z=rn()%L;for(int i=0;i<N;i++){pos[(long)a*N+i]=(x*L+y)*L+z;
      switch(rn()%6){case 0:x=(x+1)%L;break;case 1:x=(x+L-1)%L;break;case 2:y=(y+1)%L;break;case 3:y=(y+L-1)%L;break;case 4:z=(z+1)%L;break;default:z=(z+L-1)%L;}}}
    for(long k=0;k<M;k++)cnt[pos[k]]++;
    for(long k=0;k<V;k++)cnt[k+1]+=cnt[k];              /* cnt[p] = end of the list of site p */
    for(long k=0;k<M;k++)lst[--cnt[pos[k]]]=k/N;       /* now cnt[p] = start, cnt[p+1] = end  */
    long cap=1<<16,np=0;int*pa=malloc(cap*4),*pb=malloc(cap*4),*pw=malloc(cap*4),*wt=calloc(nc,4),*tou=malloc(nc*4);double sc=0,sd=0;
    for(int a=0;a<nc;a++){int nt=0;
      for(int i=0;i<N;i++){int p=pos[(long)a*N+i],z=p%L,y=(p/L)%L,x=p/L/L;
        int q[6]={((x+1)%L*L+y)*L+z,((x+L-1)%L*L+y)*L+z,(x*L+(y+1)%L)*L+z,(x*L+(y+L-1)%L)*L+z,(x*L+y)*L+(z+1)%L,(x*L+y)*L+(z+L-1)%L};
        for(int d=0;d<6;d++)for(int k=cnt[q[d]];k<cnt[q[d]+1];k++){int b=lst[k];if(b!=a){if(!wt[b])tou[nt++]=b;wt[b]++;}}}
      for(int k=0;k<nt;k++){int b=tou[k];sc+=wt[b];if(b>a){if(np==cap){cap*=2;pa=realloc(pa,cap*4);pb=realloc(pb,cap*4);pw=realloc(pw,cap*4);}pa[np]=a;pb[np]=b;pw[np++]=wt[b];}wt[b]=0;}sd+=nt;}
    free(pos);free(cnt);free(lst);
    printf("CLOUD N=%d L=%d rho=%g coils=%d contacts per coil=%.1f (mean 6 rho N = %.0f) partners=%.1f\n",N,L,rho,nc,sc/nc,6*rho*N,sd/nc);
    signed char*sp=malloc(nc),*nf=malloc(nc);uf=malloc(nc*4);double*pr=malloc(np*8);int*h=malloc(nc*4);
    for(int l=7;l<c;l++){double lam=atof(v[l]),chi=lam/(3*rho*N),q=lam/(6*rho*N);
      for(long k=0;k<np;k++)pr[k]=1-exp(-chi*pw[k]);
      for(int a=0;a<nc;a++)sp[a]=1;double m2=0,m4=0;int n=0;
      for(int t=0;t<sw+sw/5;t++){
        for(int a=0;a<nc;a++)uf[a]=a;
        for(long k=0;k<np;k++)if(sp[pa[k]]==sp[pb[k]]&&ru()<pr[k]){int x=fnd(pa[k]),y=fnd(pb[k]);if(x!=y)uf[x]=y;}
        for(int a=0;a<nc;a++){nf[a]=(rn()>>40)&1?1:-1;h[a]=0;}
        for(int a=0;a<nc;a++){int f=fnd(a);sp[a]=nf[f];h[f]++;}
        if(t>=sw/5){double a2=0,a4=0;for(int a=0;a<nc;a++){double y=(double)h[a]/nc;a2+=y*y;a4+=y*y*y*y;}m2+=a2;m4+=3*a2*a2-2*a4;n++;}}
      double big=0;for(int r=0;r<20;r++){for(int a=0;a<nc;a++){uf[a]=a;h[a]=0;}
        for(long k=0;k<np;k++)if(ru()<1-pow(1-q,pw[k])){int x=fnd(pa[k]),y=fnd(pb[k]);if(x!=y)uf[x]=y;}
        int mx=0;for(int a=0;a<nc;a++){int f=fnd(a);if(++h[f]>mx)mx=h[f];}big+=(double)mx/nc/20;}
      printf("  lambda=%.4f m2=%.6f m4=%.6f largest linked cluster=%.4f\n",lam,m2/n,m4/n,big);}
    fflush(stdout);free(pa);free(pb);free(pw);free(wt);free(tou);free(sp);free(nf);free(uf);free(pr);free(h);}
  printf("RESULT frozen done N=%d rho=%g clouds=%d\n",N,rho,clouds);return 0;}
