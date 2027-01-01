# uniform layered plate, square L x L, thickness d, point contacts at the corners; x = (d/L) sqrt(rho_c/rho_ab); exact series; unit: in-plane sheet resistance rho_ab/d
import numpy as np
def G(fx,fy,fz,x):                              # Neumann function between corners of a box 1 x 1 x x that differ in the flagged directions (fx or fy set)
    if not fx: fx,fy=fy,fx
    n=np.arange(0,80); m=np.arange(0,int(40*max(x,.2))+3)[:,None]; kk=np.pi*np.sqrt(n**2+(m/x)**2); w=(2-(n==0))*(2-(m==0))*(-1.0)**(n*fy+m*fz)
    with np.errstate(all='ignore'): g=np.where(kk>0,2*np.exp(-kk)/(kk*(1-np.exp(-2*kk))),-1/6)
    return (w*g).sum()                          # times 1/(1*1*x), times x for the unit
same=lambda x:2*(G(0,1,0,x)-G(1,1,0,x)); alt=lambda x:2*(G(0,1,1,x)-G(1,1,0,x)); L=np.log(2)/np.pi
print('x = (d/L) sqrt(rho_c/rho_ab) | reading/normal, all contacts on top | contacts alternately top and bottom (both readings are equal by symmetry)')
for x in (.05,.1,.2,.25,.3,.4,.5,.75,.9,1,1.1,1.5,2.4): print('  %.2f   %.4f   %+.4f'%(x,same(x)/L,alt(x)/L))
print('error at x = 0.3: one face %.2e, alternating %.2e'%(same(.3)/L-1,alt(.3)/L-1)); ok=abs(alt(1.0))<1e-12 and abs(same(.02)/L-1)<1e-9 and abs(alt(.02)/L-1)<1e-9 and alt(.9)>0>alt(1.1)
print('zero in BOTH readings at x = 1: %.1e; thin limit %.9f; control: one alternate contact pair exchanged for the same side at x = 1 gives %.4f, not zero'%(alt(1.0),same(.02)/L,same(1.0)/L)); k=np.arange(-200000,200000); wide=lambda x:x/np.pi*(1/np.sqrt(1+((2*k+1)*x)**2)-.5/np.sqrt(2+(2*k*x)**2)-.5/np.sqrt(2+(2*(k+1)*x)**2)).sum(); lo,hi=1.,3.   # image sources
for _ in range(50): mid=(lo+hi)/2; lo,hi=(mid,hi) if wide(mid)>0 else (lo,mid)
print('plate much wider than the square of contacts, alternating contacts: value at x = 1 %.4f, zero at x = %.4f; thin limit %.5f (ln2/2pi = %.5f)'%(wide(1.),lo,wide(.05),L/2)); ok&=abs(wide(.05)-L/2)<1e-6 and 1.6<lo<1.7; print('plate.py','PASSED' if ok else 'FAILED')
