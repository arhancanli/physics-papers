"""usage: controls.py 1|2 [high]   Controls: what must be refused is refused, and for the right reason (m = 1; K = 72, or K = 84 for the range above 57)."""
import json,os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.linalg import eigvalsh
P=int(sys.argv[1]); HIGH=sys.argv[2:]==['high']; K=84 if HIGH else 72
if P==1:
    import program1 as p; from run_program1 import makeH,slow,Box,Mode,Zeros,umax2
    U=float(umax2().sqrt().upper())*(1+1e-12); Z=Zeros(K); build=lambda:Mode(1,K,Z); mk=lambda M,d:makeH(M,d['center'],d['g'],d['kind'],d['cc']); form=lambda M,H:Box(M,H,U); W=lambda M:M.W; k2=lambda M:M.k2
    Ga=lambda M:M.Ga; Gb=lambda M:M.Gb
    def flow(e): p.EPS=p.arb(e)/100
else:
    import program2 as p; from run_program2 import makeH,slow,Form,matrices,zeros,speed2,HI,ctx
    U=speed2()**.5*(1+1e-12); ctx.prec=HI; Z=zeros(K); build=lambda:matrices(1,K,Z); mk=makeH; form=lambda M,H:Form(M,H,U); W=lambda M:M.W[0]; k2=lambda M:M.kf**2; Ga=lambda M:M.Ga[0]; Gb=lambda M:M.Gb[0]
    def flow(e): p.EPS=(e,100)
bad=0
def say(name,want,got,why):
    global bad; bad+=want!=got; print(('ok   ' if want==got else 'WRONG'),name,'->','proved' if got else 'refused','|',why,flush=True)
def rate(M,R): return np.linalg.eigvals(R*W(M)-np.diag(k2(M))).real.max()
def top(M,H,R):   # largest eigenvalue of the matrix of the reduction lemma, scaled, floating point; a proof needs a negative value
    t=1-R*U/K; A=H@(R*W(M)-np.diag(k2(M))); F=A+A.T+R*R/t*(Ga(M)+H@Gb(M)@H/K**2); s=1/np.sqrt(2*k2(M)); return eigvalsh(F*np.outer(s,s))[-1]
D=dict(kind='spec',cc=60.,g=0.); a,b=53.55859375,53.56640625
def finish():
    print('RESULT controls%s of program %d'%(' above 57' if HIGH else '',P),'OK' if not bad else 'FAILED'); sys.exit()
if HIGH:
    # a list of zeros that starts too short must be noticed, not used
    try:
        if P==1: Zeros(K,start=75)
        else: ctx.prec=HI; zeros(K,start=75)
        got,why=True,'a short list was accepted'
    except (ArithmeticError,AssertionError) as e: got,why=False,str(e)
    say('list of zeros that starts with 75 zeros of j_0 instead of 92',False,got,why)
    M=build(); H=mk(M,dict(D,cc=30.,center=64.5)); B=form(M,H); n=B.inertia()
    say('growth at 66',True,n==1 and B.neg(66.,0.),'number of negative directions %s, largest eigenvalue %.1e, growth rate %.4f'%(n,top(M,H,66.),rate(M,66.)))
    say('wrong side of the onset: growth at %.4f with the same H'%a,False,n==1 and B.neg(a,0.),'largest eigenvalue %.1e, growth rate %.5f'%(top(M,H,a),rate(M,a)))
    H=mk(M,dict(D,kind='lyap',center=66.)); B=form(M,H); n=B.inertia()
    say('decay at 66',False,n==0 and B.neg(66.,0.),'number of negative directions %s instead of 0, growth rate %.4f'%(n,rate(M,66.)))
    flow(0); M=build(); H=mk(M,dict(D,cc=30.,center=66.)); B=form(M,H); n=B.inertia()
    say('toroidal flow: growth at 66',False,n==1 and B.neg(66.,0.),'number of negative directions %s instead of 1, growth rate %.3f'%(n,rate(M,66.)))
    finish()
M=build()
H=mk(M,dict(D,center=a)); B=form(M,H); n=B.inertia()
say('decay at %.4f'%a,True,n==0 and B.neg(a,0.),'number of negative directions %s, largest eigenvalue %.1e, growth rate %.5f'%(n,top(M,H,a),rate(M,a)))
say('wrong side of the onset: decay at %.4f with the same H'%b,False,n==0 and B.neg(b,0.),'largest eigenvalue %.1e, growth rate %.5f'%(top(M,H,b),rate(M,b)))
H=mk(M,dict(D,center=b)); B=form(M,H); n=B.inertia()
say('growth at %.4f'%b,True,n==1 and B.neg(b,0.),'number of negative directions %s, largest eigenvalue %.1e, growth rate %.5f'%(n,top(M,H,b),rate(M,b)))
say('wrong side of the onset: growth at %.4f with the same H'%a,False,n==1 and B.neg(a,0.),'largest eigenvalue %.1e, growth rate %.5f'%(top(M,H,a),rate(M,a)))
# one altered matrix element: the pair of modes with the largest influence on the slow eigenvalue, changed by 5 per cent
la,v,w=slow(b*W(M)-np.diag(k2(M))); I=np.outer(w,v)*W(M); i,j=np.unravel_index(np.argmax(abs(I)),I.shape); old=W(M)[i,j]
W(M)[i,j]=old*(1-.05*np.sign(I[i,j])); B=form(M,H)
say('one element of W changed by 5 per cent: growth at %.4f'%b,False,n==1 and B.neg(b,0.),'element (%d,%d), largest eigenvalue %.1e, growth rate %.5f'%(i,j,top(M,H,b),rate(M,b))); W(M)[i,j]=old
flow(0); M=build(); H=mk(M,dict(D,kind='lyap',center=40.)); B=form(M,H); n=B.inertia()
say('toroidal flow (no poloidal part): decay on [27,54]',True,n==0 and B.neg(27.,0.) and B.neg(54.,0.),'number of negative directions %s, growth rate %.3f'%(n,rate(M,54.)))
H=mk(M,dict(D,center=b)); B=form(M,H); n=B.inertia()
say('toroidal flow: growth at %.4f'%b,False,n==1 and B.neg(b,0.),'number of negative directions %s instead of 1, growth rate %.3f'%(n,rate(M,b)))
finish()
