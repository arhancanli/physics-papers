# constants_1.py: upper bounds by upper sums on a uniform grid. All integrands Phi(E) decrease in E, E increases in every q_i on [0,pi]^d: value at the lower corner.
import numpy as np
def upper(Phis,cs,d,n):
    h=np.pi/n; s=4*np.sin(np.arange(n)*h/2)**2*(1-1e-13); tot=np.zeros(len(Phis)); 
    if d==2:
        for i in range(n):
            E=s[i]+s; E=E[1:] if i==0 else E
            for a,P in enumerate(Phis): tot[a]+=P(E).sum()
        corner=(np.pi/2)*2*h*np.log(1+np.sqrt(2))
    else:
        E2=(s[:,None]+s[None,:]).ravel()
        for i in range(n):
            E=s[i]+E2; E=E[1:] if i==0 else E
            for a,P in enumerate(Phis): tot[a]+=P(E).sum()
        corner=(np.pi/2)*(4*np.pi/8)*1.5*h*h*1.0000001
    return (tot*h**d+np.array(cs)*corner)/np.pi**d*(1+1e-9)
def kls(d,b): return lambda E:np.maximum(1-b*E,0)*np.sqrt(np.maximum(d/E-.25,0))
M={}
for d,b,n in ((2,.17,16000),(3,.13,500)):
    J=upper([kls(d,b)],[np.sqrt(d)],d,n)[0]; m=.5-b*d/2-J/np.sqrt(2)
    M[d]=m-1e-9; print('d',d,'beta',b,'J<=',J,'increasing in e:',b*d>=J/np.sqrt(2),'m>=',m-1e-9)
b=.08;d=3
P2=lambda E:np.exp(-2*b*E)/np.sqrt(E); P3=lambda E:(2-E/6)/np.sqrt(E)
g2,g3=upper([P2,P3],[1.,2.],3,500); X=np.sqrt(1.5*g2*g3); est=np.sqrt(12)/6+1e-12
M['p']=.5-b*3*(1-est)-np.sqrt(est)*X-1e-9; print('all A, d=3: g2<=',g2,'g+g1<=',g3,'X',X,'decreasing on [1/2,e*]:',b*3<=X/(2*np.sqrt(est)),'m>=',.5-b*3*(1-est)-np.sqrt(est)*X-1e-9)
print('RESULT', 'm_2>=.036', bool(M[2]>=.036), 'm_3>=.136', bool(M[3]>=.136), "m_3'>=.088", bool(M['p']>=.088))
assert M[2]>=.036 and M[3]>=.136 and M['p']>=.088
