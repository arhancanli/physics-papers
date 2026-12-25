"""Program A1.  Cavity with a hole at strong coupling: two cavity modes, two outside channels, two kinds of absorbing atoms (as linear media), in the TIME domain.
The light and matter are a network of oscillators with a positive matrix K; it is diagonalised once.  No formula for the stationary state is used for emitted or absorbed numbers.
usage: a1_spectrum.py [CSV FILE for the figure]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard
import numpy as np
n_nu, numax = 520, 7.5
dnu = numax/n_nu; nu = (np.arange(n_nu)+0.5)*dnu
Om = np.array([1.0, 1.7])
lines = [(0.9,0.5,1.1,np.array([1.0,0.5])), (1.8,0.7,2.2,np.array([-0.4,1.0]))]   # nu_a, gamma_a, s_a, u_a
Lam = 4.0
def eps_a(z,a):
    na,ga,sa,ua = lines[a]; return sa*np.outer(ua,ua)/(na**2 - z**2 - 1j*ga*z)
def kap2(v): return (2/np.pi)*(Lam**2/(Lam**2+v**2))**2
def network(G):      # G: 2 x m real matrix, coupling to channels
    m = G.shape[1]; Y = []; w = []
    for a,(na,ga,sa,ua) in enumerate(lines):
        dens = (2/np.pi)*ga*nu**2/((na**2-nu**2)**2+ga**2*nu**2)
        Y.append(np.sqrt(sa*dens*dnu)[None,:]*ua[:,None]/nu[None,:])      # Y = Om^-1 c nu^-1
        w.append(nu)
    Y = np.concatenate(Y,1); wX = np.concatenate(w)
    kapm = np.concatenate([np.sqrt(kap2(nu)*dnu)[None,:]*G[:,[j]] for j in range(m)],1); wq = np.concatenate([nu]*m)
    nX, nq = len(wX), len(wq); d = 2+nX+nq
    # potential energy = 1/2 |M y|^2, rows: Om x + Y nu X ; nu X ; nu q + kap^T x
    M = np.zeros((d,d))
    M[:2,:2] = np.diag(Om); M[:2,2:2+nX] = Y*wX[None,:]
    M[2:2+nX,2:2+nX] = np.diag(wX)
    M[2+nX:,2+nX:] = np.diag(wq); M[2+nX:,:2] = kapm.T
    K = M.T@M; del M
    e,U = np.linalg.eigh(K); assert e[0] > 0
    return dict(w=np.sqrt(e),U=U,nX=nX,m=m,wX=wX,wq=wq,chi=np.linalg.norm(Y@Y.T,2),chih=np.linalg.norm((kapm/Om[:,None])@(kapm/Om[:,None]).T,2))
def pull(net,al,be,t):   # functional al.Y(t)+be.P(t) -> coefficients at time 0
    w,U = net['w'],net['U']; A = U.T@al; B = U.T@be; c,s = np.cos(w*t),np.sin(w*t)
    return U@(c*A - w*s*B), U@(s/w*A + c*B)
def occ(al,be,vY,vP): return (np.abs(al)**2@vY + np.abs(be)**2@vP - np.imag(np.sum(np.conj(al)*be))).real   # <B* B>
def outpacket(net,j,f,t0,t):
    nX,m = net['nX'],net['m']; d = 2+nX+m*n_nu
    phase = np.conj(f)*np.exp(-1j*nu*t0)*np.exp(1j*nu*t)
    al = np.zeros(d,complex); be = np.zeros(d,complex); sl = slice(2+nX+j*n_nu,2+nX+(j+1)*n_nu)
    al[sl] = phase*np.sqrt(nu/2); be[sl] = phase*1j/np.sqrt(2*nu); return pull(net,al,be,t)
def cov0(net,betas,light):  # start: light in the cavity with given <x^2>,<p^2>; matter thermal (species a at betas[a]); outside dark
    vY = np.zeros(2+net['nX']+net['m']*n_nu); vP = vY.copy()
    vY[:2] = light[0]/Om; vP[:2] = light[1]*Om
    for a,b in enumerate(betas):
        sl = slice(2+a*n_nu,2+(a+1)*n_nu); ct = 1/np.tanh(b*nu/2); vY[sl] = ct/(2*nu); vP[sl] = ct*nu/2
    vY[2+net['nX']:] = 1/(2*net['wq']); vP[2+net['nX']:] = net['wq']/2; return vY,vP
def send(net,j,f,t0,t):     # coherent packet sent into channel j, arriving at t0; returned photon number per photon sent, per channel
    nX,m = net['nX'],net['m']; d = 2+nX+m*n_nu; b = f*np.exp(1j*nu*t0)
    y = np.zeros(d); p = np.zeros(d); sl = slice(2+nX+j*n_nu,2+nX+(j+1)*n_nu)
    y[sl] = np.sqrt(2/nu)*b.real; p[sl] = np.sqrt(2*nu)*b.imag
    w,U = net['w'],net['U']; Y0,P0 = U.T@y,U.T@p; c,s = np.cos(w*t),np.sin(w*t)
    yt,pt = U@(c*Y0+s/w*P0),U@(-w*s*Y0+c*P0)
    out = [np.sum(np.abs(np.sqrt(nu/2)*yt[2+nX+i*n_nu:2+nX+(i+1)*n_nu]+1j*pt[2+nX+i*n_nu:2+nX+(i+1)*n_nu]/np.sqrt(2*nu))**2) for i in range(m)]
    return np.array(out)
def formula(G,v):            # S(nu), absorption matrices A_a(nu) from N(z)
    k = np.sqrt(kap2(v))*G; z = v; O1 = np.diag(1/Om)
    e = np.eye(2)+sum(eps_a(z,a) for a in range(2)); Gam = G@G.T*(2/np.pi)*(np.pi/4)*Lam*(1/(1-1j*z/Lam)+1/(1-1j*z/Lam)**2)/Lam
    Nz = np.eye(2) - O1@e@O1@(z**2*np.eye(2)+1j*z*Gam); Ni = np.linalg.inv(Nz); Dinv = Ni@O1@e@O1
    S = np.eye(G.shape[1]) + 1j*np.pi*v*k.T@Dinv@k
    A = [2*np.pi*v*k.T@Ni@O1@eps_a(z,a).imag@O1@Ni.conj().T@k for a in range(2)]
    return S,A
nB = lambda b,v: 1/np.expm1(b*v)
def packet(v0,sig):
    f = np.exp(-(nu-v0)**2/(4*sig**2)); return f/np.linalg.norm(f)
if __name__ == '__main__':
    G = np.array([[0.7,0.2],[-0.3,0.6]]); net = network(G)
    print('chi (matter) %.3f  chi_h (hole) %.3f' % (net['chi'],net['chih']))
    ue = max(np.linalg.norm(S@S.conj().T+A[0]+A[1]-np.eye(2)) + np.linalg.norm(S-S.T) for S,A in (formula(G,v) for v in np.linspace(0.05,7,140)))
    print('formula: max |S S* + A1 + A2 - 1| + |S - S^T| = %.1e' % ue)
    t0,t,sig = 120.,240.,0.05
    starts = {'vacuum':(np.array([.5,.5]),np.array([.5,.5])), 'hot+squeezed':(np.array([20.,1.]),np.array([2.,9.]))}
    print('nu0 ch | beta | emitted (vacuum start) (hot start) | absorbed fraction measured x Bose | formula | abs.fraction meas. formula | Bose')
    worst = 0
    for beta in (2.,5.):
        for v0 in (0.5,1.0,1.4,2.0,2.6):
            for j in (0,1):
                f = packet(v0,sig); al,be = outpacket(net,j,f,t0,t)
                em = [occ(al,be,*cov0(net,(beta,beta),L)) for L in starts.values()]
                ab = 1-send(net,j,f,t0,t).sum()
                fo = [formula(G,v) for v in nu]; a_nu = np.array([(x[1][0]+x[1][1])[j,j].real for x in fo])
                fr = np.sum(f**2*a_nu*nB(beta,nu)); af = np.sum(f**2*a_nu)
                wB = np.sum(f**2*a_nu*nB(beta,nu))/af       # Bose function averaged over the packet with weight absorption
                worst = max(worst,abs(em[0]/(ab*wB)-1),abs(em[0]/em[1]-1))
                if beta == 5 or v0 in (0.5,2.0): print('%.1f %d | %g | %.5e %.5e | %.5e | %.5e | %.5f %.5f | %.4e' % (v0,j,beta,em[0],em[1],ab*wB,fr,ab,af,nB(beta,v0)))
    print('largest relative deviation, emitted/(measured absorption x Bose) and start dependence: %.2e' % worst)
    if len(sys.argv) > 1:       # data of the figure: beta 2, packets of width 0.05, both channels, both starts
        with open(sys.argv[1],'w') as fh:
            fh.write('# channel nu absorbed_fraction_measured emitted_vacuum_start emitted_hot_start\n')
            for j in (0,1):
                for v0 in np.arange(0.3,3.61,0.15):
                    f = packet(v0,sig); al,be = outpacket(net,j,f,t0,t); em = [occ(al,be,*cov0(net,(2.,2.),L)) for L in starts.values()]
                    fh.write('%d %.2f %.6e %.6e %.6e\n' % (j+1,v0,1-send(net,j,f,t0,t).sum(),*em))
    # two kinds of atoms at different temperatures: emission = sum alpha_a n_(T_a), not Planck times absorption
    b2 = (1.0,4.0); print('two temperatures beta = 1 and 4:')
    for v0 in (1.0,2.0):
        f = packet(v0,sig); al,be = outpacket(net,0,f,t0,t); em = occ(al,be,*cov0(net,b2,starts['vacuum']))
        fr = sum(np.sum(f**2*np.array([formula(G,v)[1][a][0,0].real*nB(b2[a],v) for v in nu])) for a in range(2)); ab = 1-send(net,0,f,t0,t).sum()
        print('nu %.1f emitted %.5e, sum alpha_a n(T_a) %.5e, emitted/absorbed %.4e, Bose at T1, T2: %.4e %.4e' % (v0,em,fr,em/ab,nB(1.,v0),nB(4.,v0)))
    del net
    # closed cavity (no hole): weak detector on u.x, up/down rates against n_B/(n_B+1); photon number against Bose
    net = network(np.zeros((2,1))); beta = 5.; u = np.zeros(2+net['nX']+n_nu); u[0]=0.8; u[1]=0.6
    vY,vP = cov0(net,(beta,beta),starts['hot+squeezed']); s = np.arange(-110,110,0.1); wd = np.exp(-(s/18.)**2/2)
    print('closed cavity, beta 5: nu | up/down | n/(n+1) averaged like the detector | up rate/absorption | Bose')
    w,U = net['w'],net['U']; Au = U.T@u
    for v0 in (0.5,1.0,1.5,2.0,2.5):
        amp = np.zeros((2,len(u)),complex)
        for si,wi in zip(s,wd):
            ph = wi*0.1*np.exp(-1j*v0*si); tt = 200.+si; amp[0] += ph*np.cos(w*tt)*Au; amp[1] += ph*np.sin(w*tt)/w*Au
        al,be = U@amp[0],U@amp[1]              # X = int w e^{-i v s} x_u(s): X takes e^{+ivs}: quanta emitted by the light: <X* X> with X ~ annihilation part
        cY,cP = np.conj(al),np.conj(be)
        up = occ(cY,cP,vY,vP); down = occ(al,be,vY,vP)
        aw = np.array([ (lambda Nz,e: (np.array([.8,.6])@(np.linalg.inv(Nz)@np.diag(1/Om)@e.imag@np.diag(1/Om)@np.linalg.inv(Nz).conj().T)@np.array([.8,.6])).real/np.pi)(np.eye(2)-np.diag(1/Om)@(np.eye(2)+eps_a(v,0)+eps_a(v,1))@np.diag(1/Om)*v**2, eps_a(v,0)+eps_a(v,1)) for v in nu])
        ww = np.exp(-(18.*(nu-v0))**2)*aw; r = np.sum(ww*nB(beta,nu))/np.sum(ww*(nB(beta,nu)+1))
        print('%.1f | %.4e | %.4e | %.4e | %.4e' % (v0,up/down,r,up/(down-up),nB(beta,v0)))
    g = net['w']; c = U[:2]; fx = (c**2)@(1/np.tanh(beta*g/2)/(2*g)); fp = (c**2)@(g/np.tanh(beta*g/2)/2)
    tt=200.; a1,b1=[],[]
    for k in (0,1):
        e = np.zeros(len(u)); e[k]=1; z=np.zeros(len(u)); a,b = pull(net,e,z,tt); a2,b2_ = pull(net,z,e,tt)
        a1.append((a**2@vY+b**2@vP).real); b1.append((a2**2@vY+b2_**2@vP).real)
    print('photon number per mode: simulated', [float('%.4f'%((Om[k]*a1[k]+b1[k]/Om[k])/2-.5)) for k in (0,1)], 'coupled Gibbs', [float('%.4f'%((Om[k]*fx[k]+fp[k]/Om[k])/2-.5)) for k in (0,1)], 'Bose', [float('%.4f'%nB(beta,o)) for o in Om])
    # weak coupling scan: coupled Gibbs photon number of mode k against Bose; bound chi_k (e^{beta w}+1)/4
    base = list(lines); print('weak coupling, beta 5: strength | n_k/Bose - 1 (modes 1, 2) | bound chi_k(e^(beta w)+1)/4')
    for lam2 in (1.,1e-1,1e-2,1e-3,1e-4):
        lines[:] = [(a,b_,lam2*c_,d_) for a,b_,c_,d_ in base]; net = network(np.zeros((2,1))); g = net['w']; c = net['U'][:2]
        n = np.array([((Om[k]*((c[k]**2)@(1/np.tanh(beta*g/2)/(2*g)))+((c[k]**2)@(g/np.tanh(beta*g/2)/2))/Om[k])/2-.5) for k in (0,1)])
        chik = np.array([sum(l[2]*l[3][k]**2/l[0]**2 for l in lines) for k in (0,1)]); bo = nB(beta,Om); bd = chik*(np.exp(beta*Om)+1)/4
        assert np.all(np.abs(n/bo-1) <= bd*1.001+1e-9); print('%g | %.4g %.4g | %.4g %.4g' % (lam2,n[0]/bo[0]-1,n[1]/bo[1]-1,bd[0],bd[1])); del net
    lines[:] = base
    print('peak memory MB %.0f' % guard.peak()); print('RESULT done')
