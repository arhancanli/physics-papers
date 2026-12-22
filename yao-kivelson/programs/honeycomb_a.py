"""Kitaev honeycomb model, isotropic J=1, kappa=0: certified energy cost of the folded one-vortex pattern (side-3 chamber: 9 sites). Same bounds as Program A."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from program_a import split,upper
def hc(s,flip):          # collapse the star builder: keep only J' bonds, triangles -> vertices
    R,C,V,F,intra,N,D=split(s,{},flip); m=~intra; return R[m]//3,C[m]//3,V[m],F[m],np.zeros(m.sum(),bool),N//3,D
P0=hc(1,set()); P=hc(3,{(2,1)})
if __name__=="__main__":
    n=60; up=upper(P,1.,n)          # per vertex (2D vertices per cell)
    # uniform: Tr|h| per cell = 2*2|1+e^{ik1}+e^{ik2}|; lower bound by convexity over grid squares
    N=1500; d=2*np.pi/N; k=(np.arange(N)+.5)*d; c=np.sinc(d/2/np.pi); f=np.abs(1+c*(np.exp(1j*k)[:,None]+np.exp(1j*k)[None,:])).mean()*4/2*(1-1e-10)
    print("honeycomb: e_uniform <= %.6f per site (known -0.7873); eps_vortex per 9-site chamber >= %.5f"%(-f/4,(f-up)/4*9))
