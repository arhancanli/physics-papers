# A weak plane in a ring of hard-core lattice bosons at zero temperature: ordered surfaces and a Josephson current at every density

Arhan Canli

| file | content |
|---|---|
| `josephson-ring.pdf`, `josephson-ring.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | two separately written test programs with controls; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

## What the paper proves

Hard-core bosons hop on a cubic lattice at temperature zero. The sample is a ring of R layers with L x L sites each, R and L of the same order
(a L <= R <= L/a). All bonds have the hopping amplitude 1, except those between the last and the first layer: this plane has the amplitude
lambda <= 1 and carries a phase phi. E(phi) is the lowest energy with N particles; the density N/(R L^2) stays between rho_1 and 1 - rho_1. No order is assumed.

1. Theorem 2.1: for L >= L_0 every layer is ordered, also the two layers at the weak plane, with one lower bound h_0 for all 0 <= lambda <= 1.
   For lambda = 0 these are two free surfaces.
2. Theorem 2.2: with X = L^2/(R - 1 + 1/lambda) (two resistances in series)

       c (1 - cos phi) X  <=  E(phi) - E(0)  <=  phi^2 X / 2        (|phi| <= pi).

   The right side holds for all sizes. The left side holds for L >= L_0 and lambda >= C/(R L^4).
3. Corollary 2.3: |dE/dphi| <= pi X; in the range of the left side the largest ground-state current is at least (2c/pi) X, and the minima of E are at the
   multiples of 2 pi only. So this current is of order lambda L^2 (coupling times area) for lambda R <= 1, and L^2/R otherwise.
4. Proposition 2.4: if lambda L^2 is at most a quarter of the gap of the open block, then E(phi) - E(0) = 2 kappa lambda L^2 (1 - cos phi) up to
   2 (lambda L^2)^2/gap. The bound gives a cosine law only if lambda L^2 is much smaller than kappa times the gap.
5. Corollary 2.6: in a designed model in which electrons move only as on-site pairs the period in magnetic flux is h/2e.

## Limits

- Lattice bosons, not electrons in a metal junction. Item 5 only renames the bosons.
- The constants h_0, c, C, L_0 exist by a compactness argument and are not computed.
- Temperature zero and equilibrium: nothing about voltages, the alternating Josephson effect, charging energies, or states that carry more current than the ground state.
- For lambda R >= 1 the largest ground-state current is not the critical current of the bulk.
- The gap of the open block is not bounded from below; for lambda < C/(R L^4) there is only item 4.
- Three dimensions, one particle per site at most, no forces between different sites.
- One input is Theorem 2.3 of the paper in the folder `twist-every-density`; its proof contains a finite inequality checked by computer programs. The
  other inputs are Lemma 3.1 of `critical-field-every-density` and Lemma 4.2 of `twist-every-density`.
- Nothing in this paper, apart from one input, has been checked by a proof assistant. No human specialist has reviewed the proofs. The search for earlier work was limited.

## Programs

The proofs of this paper use no computer. The programs test the statements on small rings by exact diagonalisation, in floating point. They say nothing about large L.

| program | what it does |
|---|---|
| `ring_energies.py` | energies and surface order of five rings with 12 to 27 sites, ten cases; with `control`: four false variants that must be refuted |
| `inequalities.py` | written separately, numpy only: compares energies with the other program and tests the single inequalities of the proof; with `control`: three false variants |
| `verify_all.sh` | runs everything |

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 logs    # seconds: reference logs only; last line LOGS COMPLETE
    sh programs/verify_all.sh python3         # about six minutes, one thread, at most 300 MB; last line ALL VERIFIED

The programs run with `python3 -I`: numpy and scipy must be installed in that Python or in a virtual environment. The paper is compiled with
`tectonic josephson-ring.tex`.
