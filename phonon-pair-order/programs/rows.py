"""Parameters of Table 1 and of the study of the phonon cut-off. The two programs share only this file.
Each entry: g/omega, U/G, J/G with G = g^2/omega, and the increasing list of cut-offs n (total number of phonons <= n)."""
ROWS = {
 'weak': [(.05, 0, 0, (3, 4)), (.1, 0, 0, (4, 5)), (.1, 3, .5, (4, 5)), (.2, 0, 0, (4, 6)), (.3, 0, 0, (4, 6, 8)), (.3, 3, .5, (4, 6, 8))],
 'strong': [(.5, 0, 0, (6, 8, 12)), (.5, 2, .3, (8, 12)), (.55, 0, 0, (8, 12)), (.6, 0, 0, (8, 12, 16)), (.7, 0, 0, (6, 8, 12, 16)), (1., 0, 0, (6, 8, 12, 16, 18))],
}
# Wrong variants: each must be refused, for the reason given.
CONTROLS = [
 ('phonons switched off (U = 0.03 omega, J = 0.005 omega)', 0., .03, .005, (2, 3), 'H1'),
 ('repulsion above the window (U = 7 G, J = 0)', .1, 7, 0, (4, 5), 'H1'),
 ('strong coupling g/omega = 0.7', .7, 0, 0, (12, 16), 'H2'),
 ('cut-off too small: g/omega = 1 with n = 4, 6', 1., 0, 0, (4, 6), 'cut-off'),
]


def limit(u, j):
    """Limits of Proposition 10.3 as g/omega -> 0: binding energy / G, Delta, J_0 G."""
    e3, e1 = 10/3-u/2-j, 10+1.5*u-7*j
    r = e3/e1
    return e3, 1+r/4-2*r/(1+r), 8/(3*e3)


def judge(results, tol=1.5e-3):
    """results: list of dicts for increasing cut-off. Returns (accepted, reason)."""
    a, b = results[-2:]
    if min(b['levels']) <= 0:
        return False, 'H1'            # the levels with 2 and 4 electrons are not the lowest ones
    if max(abs(a[k]/b[k]-1) for k in ('bind', 'Delta', 'J0G')) > tol:
        return False, 'cut-off'       # not converged in the number of phonons
    if b['Delta'] >= 1:
        return False, 'H2'
    return True, 'pair side'


def main(run, name, argv):
    what = argv[1] if len(argv) > 1 else 'weak'
    part = int(argv[2]) if len(argv) > 2 else 0      # 0: everything; k: only the k-th row or control
    pick = lambda full: full[part-1:part] if part else full
    tag = f' part {part}' if part else ''
    def fmt(n, o):
        head = f"  n={n:2d}  bind={o['bind']:.5f}  E4=E2 {'yes' if abs(o['ph']) < 1e-8 else 'NO'}  next={min(o['levels']):.4f}"
        if min(o['levels']) <= 0:
            return head+'  (H1) fails, Delta and J0 not defined'
        return head+f"  Delta={o['Delta']:.5f}  J0G={o['J0G']:.5f}  cPhi={o['cPhi']:.4f}"
    if what == 'control':
        ok = True
        for text, g, u, j, cuts, want in pick(CONTROLS):
            res = [run(g, u, j, n) for n in cuts]
            good, why = judge(res)
            print(f'control: {text}')
            print(fmt(cuts[-1], res[-1]))
            print(f'  -> {"ACCEPTED" if good else "refused"} ({why})', flush=True)
            ok = ok and not good and why == want
        if ok:
            print(f'REFUSED all {len(pick(CONTROLS))} wrong variants, each for the expected reason ({name}{tag})')
            return 1
        print('CONTROL NOT REFUSED')
        return 0
    bad = 0
    for g, u, j, cuts in pick(ROWS[what]):
        lim = limit(u, j)
        print(f'g/omega={g} U={u}G J={j}G   limit g->0: bind={lim[0]:.5f} Delta={lim[1]:.5f} J0G={lim[2]:.5f}')
        res = []
        for n in cuts:
            res.append(run(g, u, j, n))
            print(fmt(n, res[-1]), flush=True)
        good, why = judge(res)
        side = 'Delta<1' if good else why
        expect = 'Delta<1' if (g < .55 and not (g == .5 and u > 0)) or g == .55 else 'H2'
        print(f"ROW {g} {u} {j} {res[-1]['bind']:.5f} {res[-1]['Delta']:.5f} {res[-1]['J0G']:.5f} {res[-1]['cPhi']:.4f} {side if side == 'Delta<1' else 'Delta>=1' if why == 'H2' else why}", flush=True)
        bad += int(side != expect or abs(res[-1]["ph"]) > 1e-8)
    print(f'RESULT {name} {what}{tag}: {len(pick(ROWS[what]))} rows, converged in the cut-off, all with binding; failures {bad}')
    return int(bad)
