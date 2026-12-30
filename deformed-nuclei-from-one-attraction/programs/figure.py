"""Draws figure.pdf: critical exchange share (exact formula of the paper) and the angle gamma of the best determinants (from logs/shapes.log)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()
import re, sys, math, numpy as np
import matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
here=os.path.dirname(os.path.abspath(__file__)); plt.rcParams.update({'font.size':8,'pdf.fonttype':42,'font.family':'serif'})
f,(p,q)=plt.subplots(1,2,figsize=(6.6,2.6)); a=np.linspace(.3,4,400); t=a*a/(a*a+2)
al=11/32-77*t/48-21*t*t/32; be=5/64-71*t/96+69*t*t/64; ch=1/8+t/3+35*t*t/36+t**3+9*t**4/8
for n,st in ((2,':'),(3,'--'),(4,'-')):
    nu=(n-1)/2; dc=nu*(-(al+be)+np.sqrt((al-be)**2+ch))/2; M=(9/16+105*t/16-dc)/(105*t/8); p.plot(a[M<1],M[M<1],'k'+st,lw=1,label=f'A = {16+n}')
p.set_xlabel('range a / oscillator length'); p.set_ylabel('exchange share M'); p.set_ylim(0,1); p.set_xlim(.3,4); p.text(1.2,.12,'round'); p.text(2.6,.62,'prolate'); p.legend(frameon=False,fontsize=7,loc='upper right')
T={}
for l in open(os.path.join(here,'logs','shapes.log')):
    if l.startswith('TABLE'): k=tuple(re.findall(r'=(\S+)',l)[:2]); T[k]=[]
    else:
        m=re.match(r'  n=\s*(\d+) A=\d+ (\S+).*?gamma=\s*(\S+)',l)
        if m and m[3]!='--' and m[1]!='23': T[k].append((int(m[1])+16,float(m[3])))
for k,mk,lab in ((('0.0','1'),'o','M = 0'),(('0.6','1'),'s','M = 0.6')):
    x=np.array(T[k]); q.plot(x[:,0],x[:,1],mk,ms=3.5,mfc='none' if mk=='o' else 'k',mec='k',mew=.8,label=lab)
q.axhline(30,color='.7',lw=.6); q.set_xlabel('A'); q.set_ylabel('angle $\\gamma$ (degrees)'); q.set_ylim(-4,64); q.text(27.8,-1.5,'0 prolate, 60 oblate',fontsize=7); q.set_xlim(17,39); q.legend(frameon=False,fontsize=7,loc=(.02,.55))
f.tight_layout(); f.savefig(os.path.join(here,'..','figure.pdf'),metadata={'CreationDate':None}); print("RESULT done")
