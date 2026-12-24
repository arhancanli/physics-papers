# F of inequality_true.py against the evaluation mode of inequality_1; that program uses N_3op = N_3(sigma) for u > 3.4641 and sqrt3 N_3(x) below, the text takes the minimum. usage: PATH_OF_inequality_1 PATH_OF_inequality_true.py
import re,sys,subprocess,numpy as np
src=open(sys.argv[2]).read().split("for name,(beta,a,b0,mu)")[0]; same=src.replace("no=min(np.sqrt(3)*n3,Nr(3,s))","no=(Nr(3,s) if np.sqrt(tau)>3.4641 else np.sqrt(3)*n3)"); assert same!=src
A={};B={}; exec(src,A); exec(same,B); rng=np.random.default_rng(5); d1=[];d2=[]
def best(F,s,u,y):
    ls=np.linspace(-12,16,80)
    for _ in range(10): v=[F(s,u*u,(y,),*A['par']['1/2'],lam=np.exp(l))[0] for l in ls]; i=int(np.argmax(v)); ls=np.linspace(ls[max(i-1,0)],ls[min(i+1,len(ls)-1)],12)
    return max(v)
for k in range(80):
    s=np.sort(np.exp(1.3*rng.normal(size=3)))[::-1]; u=rng.uniform(0,6); y=rng.choice([1,-1]); o=subprocess.run([sys.argv[1],"1","2","777600","21600","2920","0.3","6000000"]+["%.15g"%q for q in s]+["%.15g"%u,str(y)],capture_output=True,text=True).stdout.split(); n=(1+s*s).prod()
    d1.append((best(A['Fval'],s,u,y)-float(o[0]))/n); d2.append((best(B['Fval'],s,u,y)-float(o[0]))/n)
print("text (minimum) - program 1: in [%.2e, %.2e]; same N_3op choice - program 1: in [%.2e, %.2e]"%(min(d1),max(d1),min(d2),max(d2)))
print("RESULT comparison","PASS" if max(map(abs,d2))<1e-5 and min(d1)>-1e-5 else "FAIL")
