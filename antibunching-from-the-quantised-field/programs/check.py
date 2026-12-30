"""Compares the logs with the numbers printed in the paper. usage: check.py LOGDIR [all|antibunching|sign|drive]"""
import glob, os, sys
D = sys.argv[1]; group = sys.argv[2] if len(sys.argv)>2 else 'all'; v = {}; bad = 0
for f in glob.glob(os.path.join(D,'*.log')):
    t = open(f).read()
    if 'RESULT done' not in t and os.path.basename(f)!='run_all.log': print('incomplete:',os.path.basename(f)); bad += 1
    for l in t.splitlines():
        if l.startswith('VALUE'): p = l.split(); v[p[1]] = float(p[2])
def near(n,x,tol):
    global bad
    if n not in v or abs(v[n]-x)>tol: print('not as in the paper:',n,v.get(n),'expected',x); bad += 1
def less(n,x):
    global bad
    if n not in v or not v[n]<x: print('not below',x,':',n,v.get(n)); bad += 1
if group in ('all','antibunching'):                                           # the statement tested: far fewer pairs than in classical light (value 1)
    for d,x in ((4,.05),(8,.05),(16,.05),(32,.1)): less('atom_g0.05_D%d'%d,x)
    for T,x in (('0.04',.05),('0.08',.05),('0.16',.05),('0.32',.05),('0.64',.1)): less('second_atom_g0.100_'+T,x)
    for t,x in (('0.02',.001),('0.20',.02),('1.00',.3)): less('g2_atom_'+t,x)
if group in ('all','sign'): less('spectrum_L1_formula',.01)
if group in ('all','drive'): less('mollow_L1_6',.03); less('mollow_L1_2',.03)
if group=='all':
    less('formula_error_pop',1e-12); less('formula_error_spec',1e-9); less('formula_error_integral',1e-12); less('formula_error_g2',1e-12); near('hydrogen_Gamma',.019509,1e-6)
    for t in ('0.02','0.20','1.00','3.00'): near('g2_oscillator_'+t,1,1e-6)
    for n,x in (('atom_g0.10_D4',.109),('atom_g0.07_D8',.046),('atom_g0.05_D16',.032),('atom_g0.07_D4',.033),('atom_g0.05_D8',.0145),('atom_g0.05_D4',.0113),('atom_g0.05_D32',.078)): near(n,x,6e-4)
    for n,x in (('oscillator_g0.05_D4',1.25),('oscillator_g0.05_D8',1.21),('oscillator_g0.05_D16',1.15),('oscillator_g0.05_D32',1.08)): near(n,x,6e-3)
    T = ('0.04','0.08','0.16','0.32','0.64')
    for g,row in (('limit',(.0006,.0022,.0077,.0235,.0592)),('atom_g0.200',(.0117,.0112,.0131,.0246,.0572)),('atom_g0.141',(.0030,.0043,.0083,.0233,.0583)),('atom_g0.100',(.0013,.0025,.0077,.0233,.0586))):
        for t,x in zip(T,row): near('second_%s_%s'%(g,t),x,1.01e-4)
    for g,row in (('0.200',(1.22,1.19,1.14,1.10,1.06)),('0.141',(1.06,1.06,1.05,1.04,1.03)),('0.100',(1.02,1.02,1.02,1.02,1.02))):
        for t,x in zip(T,row): near('second_oscillator_g%s_%s'%(g,t),x,6e-3)
    near('spectrum_L1_formula',.004,6e-4); near('spectrum_L1_mirrored',.625,6e-3); near('shift_velocity',v.get('shift_length',0),1e-6)
    for n,x in (('mollow_L1_6',.014),('mollow_L1_2',.019),('mollow_L1_wrong_drive_6',.30),('mollow_L1_wrong_drive_2',.29)): near(n,x,6e-3)
    near('mollow_photons_field_6',.7026,2e-4); near('mollow_photons_formula_6',.7026,2e-4)
print('%d values read, group %s, %d not as expected'%(len(v),group,bad)); sys.exit(1 if bad else 0)
