# usage: run_onset.py MODE M lnPc lnTc lnR lnL [-N order] [-prec bits] [-box e]   MODE: star | onset | time
import sys,os,time,resource; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ball7 import *
ap=argparse.ArgumentParser(); ap.add_argument('mode'); ap.add_argument('v',nargs=5); ap.add_argument('-N',type=int,default=150); ap.add_argument('-prec',type=int,default=560); ap.add_argument('-kap',default='4'); ap.add_argument('-frac',type=float,default=.45); ap.add_argument('-box',default='1e-60'); ap.add_argument('-Xc',default='4e-4'); ap.add_argument('-core',default='auto'); a=ap.parse_args(sys.argv[1:])
setattr(ctx,'prec',a.prec); setup(); M=Q(a.v[0]); u=[Q(x) for x in a.v[1:]]; T0=time.time(); core=a.core if a.core in('auto','onset') else int(a.core); z=[arb(0)]*5; on=a.mode=='onset'
def fl(x,n=22): return x.str(n)
for N,pr in ((26,160),(44,240),(70,360),(110,560)):   # Newton without rigour, growing order
    ctx.prec=pr; setup(); S=Star(N,pr,2.5,.6,False,Xc=a.Xc); F,J,inf=shoot(u,M,S,z,core=core)
    J=arb_mat(4,5,[x.mid() for x in J.entries()]); F=[x.mid() for x in F]
    if on:
        g=g0fun(D(u[0],[arb(1),None,None,None]),D(u[1],[None,arb(1),None,None]))[0]; J5=arb_mat(5,5,J.entries()+[g.d[0],g.d[1],0,0,0]); d=J5.solve(arb_mat(5,1,F+[g.v]))
        if S.nst: M=(M-d[4,0]).mid()
    else: d=sub(J,range(4)).solve(arb_mat(4,1,F))
    u=[(u[i]-d[i,0]).mid() for i in range(4)]
    print('newton N=%d steps %s max du %.2e  L=%s R=%s  %.1fs'%(N,inf['n'],max(float(abs(d[i,0])) for i in range(4)),fl(u[3].exp(),14),fl(u[2].exp(),14),time.time()-T0),flush=True)
if a.mode=='time': sys.exit()
ctx.prec=a.prec; setup(); bx=Q(a.box); box=[bx]*4+[bx if on else arb(0)]; S=Star(a.N,a.prec,a.kap,a.frac,True,Xc=a.Xc); S.seven=on; F,J,inf=shoot(u,M,S,box,core='onset' if on else core)
n=5 if on else 4
if on: dv=D; g=g0fun(D(u[0]+arb(0,bx),[arb(1),None,None,None]),D(u[1]+arb(0,bx),[None,arb(1),None,None]))[0]; gm=g0fun(u[0],u[1])[0]; JJ=arb_mat(5,5,J.entries()+[g.d[0],g.d[1],0,0,0]); FF=arb_mat(5,1,F+[gm])
else: JJ=sub(J,range(4)); FF=arb_mat(4,1,F)
C=arb_mat(n,n,[x.mid() for x in JJ.entries()]).inv(); C=arb_mat(n,n,[x.mid() for x in C.entries()]); b=C*FF; E=C*JJ; ok=True; r=[]
for i in range(n):
    q=sum((mag((1 if i==j else 0)-E[i,j]) for j in range(n)),arb(0)); r.append((float(mag(b[i,0])),float(q))); ok=ok and bool(mag(b[i,0])+q*bx<bx)
b0=max(x[0] for x in r); q0=max(x[1] for x in r); err=Q('1e-60') if ok else arb('inf'); err=arb(b0*1.0001/(1-q0))+arb(10)**-300 if ok else err
print('disc/radius: min %.2f mean %.2f; errors at the match: value %.1e box %.1e'%(min(S.fr),sum(S.fr)/len(S.fr),max(float(mag(x)) for x in [f.rad() for f in F]),max(float(x) for x in inf['dev'])))
print('NK |CF| %.1e  |1-CJ| %.1e  box %s  steps %s zone %.1e'%(b0,q0,a.box,inf['n'],S.zone))
e=lambda x:x+arb(0,err); nd=30
if ok:
    print('M=%s'%(fl(e(M) if on else M,nd))); [print(nm,fl(e(x),nd)) for nm,x in zip(('lnPc','lnTc','lnR ','lnL '),u)]; print('L',fl(e(u[3]).exp(),nd),'R',fl(e(u[2]).exp(),nd),'Tc',fl(e(u[1]).exp(),nd))
    J4=sub(J,range(4)); du=J4.solve(arb_mat(4,1,[-J[i,4] for i in range(4)])); print('du/dM',[fl(du[i,0],20) for i in range(4)]); MM=e(M) if on else M; print('k=dlnL/dlnM',fl(MM*du[3,0],nd))
    gg=g0fun(D(e(u[0]),[arb(1),None,None,None]),D(e(u[1]),[None,arb(1),None,None])); print('gradrad(0)',fl(gg[1].v,15),'g0',fl(gg[0].v,15)); bb=gg[0].d[0]*du[0,0]+gg[0].d[1]*du[1,0]; print('b=dg0/dM',fl(bb,15),'dg/dx(0) (floating)',fl(inf['gx'],15),'x_c',fl(inf['xc'],15),'r_c',fl(inf['xc'].sqrt(),15))
    for ed in inf['edges']: print('edge: lnP %s T %s r %s m %s'%(fl(ed[0],12),fl(ed[1].exp(),12),fl(ed[2].exp(),12),fl(ed[3],12)))
if ok and on:
    km,kl,K0,cc,ga=kickconst(u,bx); w=J4.solve(arb_mat(4,1,inf['kick'])); q=bb/cc; q7=(q.log()*7/2).exp()
    print('c=-dg/dx(0)',fl(cc,15),'d(r_c^2)/dM=b/c',fl(q,15),'jump of second derivative of lnTc',fl(-K0*q*q,15)); print('COEFFICIENT of (M-M*)^(7/2): lnR',fl(w[2,0]*q7,15),'lnL',fl(w[3,0]*q7,15),'non-zero',bool(w[2,0]*q7<0),bool(w[3,0]*q7>0))
print('RESULT',ok,a.mode,'M',a.v[0],'%.0fs %.0f MB'%(time.time()-T0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
