// Program 1 for the paced model: outer bounds for ALL solutions at once, for boxes of parameters and all perturbations |p| <= eta, Lip(p) <= Lp of the insolation I.
// state g: v' = -I/ti + 1/tg ; state d: v' = -I/ti - v/td ; g -> d when I >= I0 and I + v > V0 ; d -> g when I < I0. All start times between KM and TB ka, v in [V0LO,V0HI], both states.
// usage: paced1 FORCING.bin KM M TB eta Lp  ti_lo ti_hi 0  tg_lo tg_hi 0  td_lo td_hi 0  I0_lo I0_hi 0  V0_lo V0_hi 0      environment: V0LO, V0HI, DEPTH (largest number of halvings)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define TM 975.0
#define NEV 13
#define PAD 1e-12      // every quantity below 1e2 in modulus, fewer than 40 operations per bound: rounding error < 4.5e-13
typedef struct{double l,h;int on;}S;
static S none(){S s={1e9,-1e9,0};return s;}
static void add(S*s,double l,double h){ if(l>h)return; if(!s->on){s->l=l;s->h=h;s->on=1;} else {if(l<s->l)s->l=l; if(h>s->h)s->h=h;} }
static double mn(double a,double b){return a<b?a:b;} static double mx(double a,double b){return a>b?a:b;}
int main(int c,char**a){
  int KM=atoi(a[2]),M=atoi(a[3]),TB=atoi(a[4]); double eta=atof(a[5]),Lp=atof(a[6]); double lo[5],hi[5]; int n[5];
  for(int i=0;i<5;i++){lo[i]=atof(a[7+3*i]);hi[i]=atof(a[8+3*i]);n[i]=atoi(a[9+3*i]);}
  long N=(long)KM*M; double*F=malloc(N*48); FILE*f=fopen(a[1],"rb"); if(fread(F,48,N,f)!=(size_t)N)return 2; fclose(f); double h=1./M;
  double vs0=getenv("V0LO")?atof(getenv("V0LO")):0,vs1=getenv("V0HI")?atof(getenv("V0HI")):10; double hl=1e9,hh=-1e9;
  int ncell=0,nw0=NEV,cells=0,bad=0,why[128]={0}; static double wl[64],wh[64];  static double rl[64],rh[64]; double Wmax[3]={0,0,0},kapmax=0,wid=0,merge=1e9; double vmaxall=-9,vminall=9;
  for(int i=0;i<64;i++){wl[i]=1e9;wh[i]=-1e9;rl[i]=1e9;rh[i]=-1e9;}
  int cap=1<<22,qn=0,maxd=getenv("DEPTH")?atoi(getenv("DEPTH")):20; double(*Q)[11]=malloc(sizeof(double)*11*(size_t)cap); long done=0; double volbad=0,volok=0; double wt[5]={.111,.0333,.05,.6,.2}; double full[5];
  for(int i=0;i<5;i++)full[i]=hi[i]-lo[i];
  for(int i=0;i<5;i++){Q[0][2*i]=lo[i];Q[0][2*i+1]=hi[i];} Q[0][10]=0; qn=1;
  while(qn>0){ qn--; double pl[5],ph[5],pl0[5],ph0[5]; int dep=(int)Q[qn][10]; int q=done; done++; for(int i=0;i<5;i++){pl0[i]=Q[qn][2*i];ph0[i]=Q[qn][2*i+1];pl[i]=pl0[i]-1e-14;ph[i]=ph0[i]+1e-14;}
    wt[0]=.6;wt[1]=.12;wt[2]=.12;wt[3]=1.2;wt[4]=1.; int sp=0; if(dep<8)goto split;
    double Al=1/ph[0]-1e-15,Ah=1/pl[0]+1e-15,Gl=1/ph[1]-1e-15,Gh=1/pl[1]+1e-15,Dl=1/ph[2]-1e-15,Dh=1/pl[2]+1e-15,I0l=pl[3],I0h=ph[3],Vl=pl[4],Vh=ph[4];
    S g=none(),d=none(); double W=-1,Wat[3]={-1,-1,-1}; int nw=0,fail=0; double kcell=0; double ws=-1,rs=-1; int phase=0; // phase 0 unmerged,1 pure g,2 onset window,3 pure d,4 return window
    double kap=1,Mm=0,mm=1e9,dstart=0; double tw=-1; static double cwl[64],cwh[64],crl[64],crh[64];
    for(long k=0;k<N;k++){ double t=KM-(double)k*h; // age at the start of the step (exact dyadic)
      if(t>=TB){add(&g,vs0,vs1);add(&d,vs0,vs1);}
      double*x=F+6*k,Il=x[0]-eta,Iu=x[1]+eta,Ml=x[2]-eta,Mu=x[3]+eta;
      double fl=mn(Al*Ml,Ah*Ml),fu=mx(Al*Mu,Ah*Mu),rl_=mn(Al*Il,Ah*Il),ru_=mx(Al*Iu,Ah*Iu); // A*mean, A*I
      int canT=Iu>=I0l,sureI=Il>=I0h,canR=Il<I0h,mustR=Iu<I0l; S g2=none(),d2=none();
      if(g.on){ double up=h*mx(Gh-rl_,0),dn=h*mn(Gl-ru_,0); int trig=canT&&(Iu+g.h+up>Vl-PAD); if(trig&&phase==4&&t<=TM)fail|=64;
        double vb=mx(fabs(g.l),fabs(g.h))+1; double Rl=mn(Gl-ru_,-ru_-mx(Dh*(g.h+up),Dl*(g.h+up))),Rh=mx(Gh-rl_,-rl_-mn(Dl*(g.l+dn-h*vb),Dh*(g.l+dn-h*vb)));
        if(!trig) add(&g2,g.l+h*(Gl-fu)-PAD,g.h+h*(Gh-fl)+PAD);
        else { double cst=mx(g.l,Vl-Iu-up-PAD); add(&d2,cst+h*mn(Rl,0)-PAD,g.h+h*mx(Rh,0)+PAD);
          if(canR) add(&g2,g.l+h*mn(Rl,0)-PAD,g.h+h*mx(Rh,0)+PAD);
          else { double top=mn(g.h,Vh-Il+PAD); if(top>=g.l) add(&g2,g.l+h*(Gl-fu)-PAD,top+h*(Gh-fl)+PAD);} } }
      if(d.on){ double el=1-Dh*h,eh=1-Dl*h+Dh*Dh*h*h/2; double am=mx(fabs(rl_),fabs(ru_))*h*h*Dh; // exp(-Dh) in [1-Dh,1-Dh+(Dh)^2/2]
        double lo1=mn(d.l*el,d.l*eh)-h*fu-am-PAD,hi1=mx(d.h*el,d.h*eh)-h*fl+am+PAD;
        if(!canR) add(&d2,lo1,hi1); else { double Rl=mn(-ru_-mx(Dh*(d.h+1),0),Gl-ru_),Rh=mx(-rl_-mn(Dh*(d.l-1),0),Gh-rl_);
          double A1=mn(lo1,d.l+h*mn(Rl,0)-PAD),A2=mx(hi1,d.h+h*mx(Rh,0)+PAD); if(!mustR) add(&d2,A1,A2); add(&g2,A1,A2);
          } }
      // bookkeeping
      if(g2.on&&d2.on&&mustR) {double u=mn(g2.l,d2.l),v=mx(g2.h,d2.h); g2.l=u;g2.h=v;d2=none();}
      int pg=g2.on&&!d2.on,pd=d2.on&&!g2.on;
      if(phase==0){ if(t<TB&&(pg||pd)&&( (pg?g2.h-g2.l:d2.h-d2.l)<(t>TM?0.5:20))){phase=pg?1:3; W=pg?g2.h-g2.l:d2.h-d2.l; tw=t; dstart=t-h; } }
      else if(phase==1){ if(!pg){ phase=2; ws=t; mm=1e9;Mm=0;} }
      else if(phase==3){ if(!pd){ phase=4; rs=t; W*=exp(-Dl*(dstart-t))*(1+1e-12); } }
      if(phase==2){ // window: slope of I+v in state g, and size of the derivative jump v*D+G
        mm=mn(mm,x[4]-Lp+Gl-ru_); double top=mx(g.on?g.h:-9,d.on?d.h:-9)+h*2; Mm=mx(Mm,Dh*mx(top,0)+Gh);
        if(pd){ phase=3; dstart=t-h; double kp=1; if(mm<=0.02){ if(t<=TM)fail|=2; kp=1e9; if(t>TM)phase=0; } else {kp=mx(1,Mm/mm-1);} W*=kp*(1+1e-12); if(t<TM&&kp>kcell)kcell=kp;
          if(t<TM){cwl[nw]=t-h;cwh[nw]=ws;nw++;} } else if(pg){ if(t>TM){phase=0;W=-1;} else {fail|=1;phase=1;}} if(t<=TM&&canR&&x[4]-Lp<=0)fail|=4; /* I must rise where it can still be below I0 */ }
      if(phase==4){ if(pg){phase=1; if(t<TM&&nw>0){crl[nw-1]=t-h;crh[nw-1]=rs;} } else if(pd) { if(t<=TM)fail|=8; phase=3;dstart=t-h;} }
      for(int i=0;i<3;i++){double T=(i==0?900:i==1?500:1); if(t-h<=T&&Wat[i]<0&&phase>0)Wat[i]=W;}
      if(t<TM){ double u=mn(g2.on?g2.l:9,d2.on?d2.l:9),v=mx(g2.on?g2.h:-9,d2.on?d2.h:-9); wid=mx(wid,v-u); vmaxall=mx(vmaxall,v);vminall=mn(vminall,u);}
      if(t>=TB){hl=mn(hl,mn(g2.on?g2.l:9,d2.on?d2.l:9));hh=mx(hh,mx(g2.on?g2.h:-9,d2.on?d2.h:-9));}
      g=g2;d=d2; if(!g.on&&!d.on){fail|=16;break;}
    }
    if(phase==0)fail|=32;  if(tw<merge)merge=tw; if((fail||nw!=NEV)&&dep<maxd) goto split; double vol=1; for(int i=0;i<5;i++)if(full[i]>0)vol*=(ph0[i]-pl0[i])/full[i]; if(fail||nw!=NEV)volbad+=vol; else volok+=vol; ncell++; if(fail||nw!=NEV){bad++; why[fail&127]++; if(bad<4)printf("BAD cell %d fail %d events %d phase %d ti %.4f-%.4f V0 %.4f-%.4f\n",q,fail,nw,phase,pl[0],ph[0],pl[4],ph[4]);}
    else for(int i=0;i<nw;i++){wl[i]=mn(wl[i],cwl[i]);wh[i]=mx(wh[i],cwh[i]); rl[i]=mn(rl[i],crl[i]);rh[i]=mx(rh[i],crh[i]);}
    if(!fail&&nw==NEV)kapmax=mx(kapmax,kcell);
    if(!fail&&nw==NEV)for(int i=0;i<3;i++)Wmax[i]=mx(Wmax[i],Wat[i]);
    continue;
    split:; { double best=-1; for(int i=0;i<5;i++){double w=(ph0[i]-pl0[i])*wt[i]; if(w>best){best=w;sp=i;}} double m=(pl0[sp]+ph0[sp])/2; if(qn+2>=cap)return 3;
      for(int s2=0;s2<2;s2++){ for(int i=0;i<5;i++){Q[qn][2*i]=pl0[i];Q[qn][2*i+1]=ph0[i];} if(s2)Q[qn][2*sp]=m; else Q[qn][2*sp+1]=m; Q[qn][10]=dep+1; qn++; } }
  }
  printf("hull while starting: [%.4f,%.4f]\n",hl,hh);
  printf("runs %ld ok volume %.6f bad volume %.6f\n",done,volok,volbad); cells=ncell;
  printf("cells %d bad %d events %d merged by age %.2f ; width max %.3f v in [%.3f,%.3f]\n",cells,bad,nw0,merge,wid,vminall,vmaxall);
  for(int i=0;i<nw0;i++)printf("  onset [%.3f,%.3f]  end [%.3f,%.3f]\n",wh[i],wl[i],rh[i],rl[i]);
  for(int i=0;i<128;i++)if(why[i])printf("fail code %d: %d cells\n",i,why[i]);
  printf("RESULT %s difference of two solutions: at 900 ka <= %.3g, 500 ka <= %.3g, 1 ka <= %.3g ; largest switch factor %.3g\n",bad?"FAIL":"PASS",Wmax[0],Wmax[1],Wmax[2],kapmax);
  return bad!=0; }
