# Test of Sections 4 and 6: adapted cells, excluded and dense cells, cut-off functions, count of the flux.  Floating point.   usage: cells.py [control]
import sys, numpy as np, resource
from scipy import ndimage, fft
control = len(sys.argv) > 1; rng = np.random.default_rng(7); bad = []
def around(S, m):                                            # periodic sum over (2m+1) x (2m+1) blocks
    for ax in (0, 1): S = sum(np.roll(S, s, ax) for s in range(-m, m+1))
    return S
# ---- part 1: the stopping rule and the ratio of neighbouring cells, eight generations, field squares given as point masses
def part1(L=2**15, top=2048, low=16):
    n = 3000; cl = rng.integers(0, L, (40, 2)); pos = (cl[rng.integers(0, 40, n)]+rng.normal(size=(n, 2))*10**rng.uniform(0, 3.5, (n, 1))).astype(int) % L
    w = 10**rng.uniform(-9, -2, n); cells = []; alive = None; b = top
    while True:
        M = L//b; S = np.zeros((M, M), np.float32); np.add.at(S, (pos[:, 0]//b, pos[:, 1]//b), w.astype(np.float32))
        good = b*b*around(S, 4) <= np.log(b)**-4.
        if alive is None: alive = np.ones((M, M), bool)
        cells.append((b, alive & good, alive & ~good if b == low else None)); alive = np.repeat(np.repeat(alive & ~good, 2, 0), 2, 1)
        if b == low: break
        b //= 2
    # smallest and largest side of a cell in every block of side low, then maximum filter over 5Q
    worst = 0; tot3 = 0.; paid = 0.
    M = L//low; side = np.zeros((M, M), np.int16)
    for b, g, bd in cells:
        for m_ in (g, bd):
            if m_ is not None: side += np.repeat(np.repeat(m_.astype(np.int16)*b, b//low, 0), b//low, 1)
        tot3 += g.sum()/b**3
    assert (side > 0).all()
    for b, g, _ in cells:                                    # smallest side met by 5Q (Q good of side b) by block minima
        f = b//low; mn = side.reshape(M//f, f, M//f, f).min((1, 3)); mn = ndimage.minimum_filter(mn, 5, mode='wrap')
        if g.any(): worst = max(worst, b/mn[g].min())
    count = [int(g.sum()) for _, g, _ in cells]+[int(cells[-1][2].sum())]
    print('part 1: good cells by side %s, bad cells %d; largest ratio of sides within 5Q: %.0f (at most 8 allowed)' % (count[:-1], count[-1], worst))
    if worst > 8 or count[-1] == 0 or sum(c > 0 for c in count) < 5: bad.append('part 1')
for _ in range(3): part1()
print('memory after part 1: %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
# ---- part 2: L = 2048, cells of side 128, 64, 32; flux and vortices in different places; vortices in clusters
L = 2048; tau = .1; lamb = 400.
q = 2-2*np.cos(2*np.pi*np.arange(L)/L); eps = (q[:, None]+q[None, :L//2+1]).astype(np.float32)
def part2(name, vort, flux):
    n = np.zeros((L, L), np.float32); B = np.zeros((L, L), np.float32); src = np.zeros((L, L), np.float32)
    for x, y, s in vort: n[x % L, y % L] += s
    for x, y, s, r in flux:                                  # r > 0: flux 2 pi s in a square of side 2r+1; r = 0: screened profile
        if r: B[np.ix_(np.arange(x-r, x+r+1) % L, np.arange(y-r, y+r+1) % L)] += 2*np.pi*s/(2*r+1)**2
        else: src[x % L, y % L] += 2*np.pi*s
    ph = fft.rfft2(src, overwrite_x=True); del src; ph /= 1+np.float32(lamb**2)*eps; B += fft.irfft2(ph, s=(L, L), overwrite_x=True); del ph; k = n.sum(); assert abs(B.sum()/2/np.pi-k) < 1e-2
    core = ndimage.binary_dilation(n != 0, np.ones((3, 3)))
    lab, _ = ndimage.label(core, np.ones((3, 3))); box = ndimage.find_objects(lab)
    ph = fft.rfft2(B-np.float32(2*np.pi)*n, overwrite_x=True); z = eps[0, 0]; eps[0, 0] = 1; ph /= eps; eps[0, 0] = z; ph[0, 0] = 0; ph = fft.irfft2(ph, s=(L, L), overwrite_x=True)
    S = {b: np.einsum('ijkl,ijkl->ik', *(2*[B.reshape(L//b, b, L//b, b)]), dtype=np.float64) for b in (128, 64, 32)}; N = {b: (n != 0).reshape(L//b, b, L//b, b).sum((1, 3)) for b in S}
    alive = np.ones((16, 16), bool); good = {}
    for b in (128, 64, 32):
        g = alive & (b*b*around(S[b], 4) <= tau); good[b] = g; badc = alive & ~g; alive = np.repeat(np.repeat(badc, 2, 0), 2, 1)
    badmap = badc; reg = []; dense = 0; near = 0; NQ = {}
    for b, g in good.items():
        f = b//32; anyb = badmap.reshape(64//f, f, 64//f, f).any((1, 3)); nb = around(anyb.astype(int), 2) > 0; NN = around(N[b], 2)
        for i, j in zip(*np.nonzero(g)):
            if nb[i, j]: near += 1
            elif NN[i, j] > b//16: dense += 1
            else: reg.append((b, i, j)); NQ[b, i, j] = NN[i, j]
    Psi = np.ones((L, L), np.float32); sumD = 0.; lip = 0.; vp = np.argwhere(n != 0); vs = n[n != 0]
    def h(lo, b, spans):                                     # one-dimensional cut-off, constant on the spans
        z = b//4; t = np.arange(lo-b, lo+2*b); fr = np.zeros(len(t), bool); 
        for s0, s1 in spans:
            s0 += round((lo-s0)/L)*L if abs(lo-s0) > L/2 else 0
            a0 = s0; a1 = a0+(s1-s0) if s1 >= s0 else s1
            fr |= (t >= s0) & (t <= a1)
        out = np.ones(len(t)); 
        for sg, st in ((-1, b), (1, 2*b-1)):
            idx = [st+sg*i for i in range(1, z+1)]; ok = [not (fr[i] and fr[i-sg]) or control for i in idx]; c = 1/max(sum(ok), 1); v = 1.
            for i, o in zip(idx, ok): v = max(v-c*o, 0.); out[i] = v if v > 1e-9 else 0.
            end = st+sg*(z+1); out[(slice(0, end+1) if sg < 0 else slice(end, None))] = 0
            nonlocal_l[0] = max(nonlocal_l[0], c*b)
        return out
    nonlocal_l = [0.]
    for b, i, j in reg:
        x0, y0 = i*b, j*b; rows = np.arange(x0-b, x0+2*b) % L; cols = np.arange(y0-b, y0+2*b) % L
        ids = np.unique(lab[np.ix_(rows, cols)]); ids = ids[ids > 0]
        def spans(ax, lo):
            r = []
            for q_ in ids:
                s0, s1 = box[q_-1][ax].start, box[q_-1][ax].stop-1
                for sh in (-L, 0, L):
                    if s1+sh >= lo-b and s0+sh < lo+2*b: r.append((s0+sh, s1+sh))
            return r
        chi = np.outer(h(x0, b, spans(0, x0)), h(y0, b, spans(1, y0))); W = Psi[np.ix_(rows, cols)]; psi = chi*W; Psi[np.ix_(rows, cols)] = W*(1-chi)
        dx = (vp[:, 0]-x0+b) % L; dy = (vp[:, 1]-y0+b) % L; ins = (dx < 3*b) & (dy < 3*b); sumD += abs((psi[dx[ins], dy[ins]]*vs[ins]).sum())
    inner = 0.; E2 = 0.; err = 0.; E1 = 0.
    for i in range(0, L, 128):                               # in strips, to keep the memory small
        r0 = np.arange(i, i+128); r1 = (r0+1) % L; P0 = Psi[r0].astype(np.float64); p0 = ph[r0].astype(np.float64); c0 = core[r0]
        for P1, p1, c1 in ((Psi[r1], ph[r1], core[r1]), (np.roll(P0, -1, 1), np.roll(p0, -1, 1), np.roll(c0, -1, 1))):
            t = (P0-P1)*(p1-p0)*~(c0 & c1); inner += t.sum(); E2 += abs(t).sum()
        E1 += (P0*abs(B[r0])).sum(); err += ((1-P0)*(B[r0]-2*np.pi*n[r0].astype(np.float64))).sum()
    err -= inner; lhs = 2*np.pi*sumD; rhs = 2*np.pi*abs(k)-E1-E2
    osc = max([np.ptp(Psi[box[q_]][lab[box[q_]] == q_+1]) for q_ in range(len(box))]+[0.])
    print('part 2, %s: net flux %d; cells: regular %d, bad %d, next to bad %d, dense %d; identity error %.1e; oscillation of the cut-offs on cores %.1e; slope x side %.1f; sum|D_Q| = %.2f >= k - (excluded flux %.2f) - (edge current %.2f) = %.2f'
          % (name, k, len(reg), badmap.sum(), near, dense, err, osc, nonlocal_l[0], sumD, E1/2/np.pi, E2/2/np.pi, rhs/2/np.pi))
    if abs(err) > .02 or osc > 1e-9 or lhs < rhs-1e-2 or not reg: bad.append(name)
    return badmap.sum(), dense
R = lambda m: rng.integers(0, L, (m, 2)); D = 0; Bd = 0
v = R(6); s = [(x, y, 1) for x, y in v]; part2('flux at the vortices', s, [(x, y, 1, 0) for x, y in v])
f = R(6); a_, b_ = part2('flux away from the vortices, partly squeezed', s, [(x, y, 1, 0 if i < 3 else 3) for i, (x, y) in enumerate(f)]); Bd += a_; D += b_
c = R(2); cl = [(c[i % 2][0]+rng.integers(-40, 41), c[i % 2][1]+rng.integers(-40, 41), 1 if (i//2) % 2 else -1) for i in range(40)]+[(c[i][0], c[i][1]+50, 1) for i in (0, 1)]+s; kk = sum(x[2] for x in cl)
a_, b_ = part2('two dense clusters of both signs and six vortices', cl, [(x, y, 1, 0) for x, y in R(kk)]); Bd += a_; D += b_
pr = R(150); pairs = [t for x, y in pr for t in ((x, y, 1), (x+6, y+3, -1))]+s
a_, b_ = part2('150 pairs and six vortices, squeezed flux', pairs, [(x, y, 1, 3) for x, y in f]); Bd += a_; D += b_
if not (Bd and D): bad.append('no bad or no dense cell occurred')
print('memory %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
print('RESULT cells '+('FAILED: '+'; '.join(bad) if bad else 'ok')); sys.exit(1 if bad else 0)
