# Table of laser powers (interval arithmetic, weights from a search) and the rate of photon scattering (estimate, not part of the theorems)
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
guard()
import beam
u = beam.up
for P, Ts in (('0.1', (1,)), ('0.3', (1,)), ('1', (1, 60)), ('3', (1,)), ('10', (1,)), ('30', (1, .1)), ('100', (.001,))):
    r = beam.trap(P=P, verbose=False); print('P=%s depth_mK=%.4f period_us=%.4f rate_per_s=%.4g delta=%.3g photons_per_s=%.4g ' % (P, u(r['depth_uK'])/1e3, u(r['period_us']), u(r['rate_per_s']), u(r['dV_rel']), u(r['scat']))+' '.join('outside(%g)<=%.5f' % (T, beam.region(r, 4., T)[1]) for T in Ts))
print('RESULT table done')
