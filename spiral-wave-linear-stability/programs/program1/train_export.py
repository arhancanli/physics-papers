"""Small file with the enclosure of the wave train for ALL omega=omega_c+e, |e|<=DE=3e-10 (the interval of the accepted theorem; r0, ra hold for |e|<=5e-10), from the series file of the accepted existence proof.  usage: train_export.py ser.npz OUT.npz"""
import sys, numpy as np
s=np.load(sys.argv[1]); N=int(s["N"]); DE=3e-10; Q=s["Q"][0]; a=s["a"][0]
print({k:s[k].shape for k in s.files}); m=np.arange(-N,N+1)
q=Q[0]; rad=sum(np.abs(Q[l]).sum()*DE**l for l in range(1,len(Q)))+float(s["r0"][0])+1e-14; kr=sum(abs(a[l])*DE**l for l in range(1,len(a)))+float(s["ra"][0])+1e-16
n=200; rad+=np.abs(q[np.abs(m)>n]).sum(); q=q[np.abs(m)<=n]; q=.5*(q+np.conj(q[::-1]))
np.savez(sys.argv[2],q=q,rad=rad*1.001,k=float(a[0].real),kr=kr*1.001,om=float(s["omega"]),omr=DE); print("k",float(a[0].real),"+-",kr,"l1 radius of Q",rad,"tail coefficient",abs(q[-1]))
