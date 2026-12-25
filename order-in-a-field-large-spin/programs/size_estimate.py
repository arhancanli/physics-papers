# size_estimate.py: ordinary floating point, no part of a proof.
# (1) how large the dimension must be at least for the proof of Theorem 2.6 to start; (2) energy of a density wave for hopping in a box.
import math
def bracket(eps, mm):                                      # H(eps)-c_1 (1-eps)^2 m_*^2/B with B = 4 (gamma eps)^(-1/2), gamma = 1/6
    H = -eps*math.log(eps)-(1-eps)*math.log(1-eps); return H-(4/9)/(8*math.sqrt(2))*(1-eps)**2*mm*math.sqrt(eps/6)/4
for zs in (0., .5, .9):
    eps = 1e-2
    while bracket(eps, (1-zs*zs)/2) >= 0: eps *= .98
    print('zeta_* = %.1f: eps at most %.2g; a site has a good neighbour only if d > 4.5/eps = %.2g' % (zs, eps, 4.5/eps))
R = 419; ker = lambda q: sum(math.cos(q*x) for x in range(-R, R+1))/(2*R+1)
mn = min(ker(i*1e-5) for i in range(1, 3000)); print('smallest value of the normalised box kernel %.3f; energy per site and partner at half filling: pairs -0.250, density wave at least %.3f' % (mn, mn/4))
print('RESULT DONE')
