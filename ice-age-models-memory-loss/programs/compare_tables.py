# The two tables of E at the integer ages. usage: compare_tables.py OUT1 M1 OUT2 M2
import sys, numpy as np
a,b=[np.fromfile(sys.argv[i]+'.bin').reshape(-1,6)[::int(sys.argv[i+1])] for i in (1,3)]; p,q=np.fromfile(sys.argv[1]+'.par')[:6],np.fromfile(sys.argv[3]+'.par')[:6]
d0,d1,dp=abs(a[:,0]-b[:,0]).max(),abs(a[:,2]-b[:,2]).max(),abs(p-q).max(); print('RESULT tables %s: E differs by at most %.2g, its slope by %.2g, lam and m by %.2g'%('PASS' if max(d0,d1,dp)<1e-11 else 'FAIL',d0,d1,dp))
