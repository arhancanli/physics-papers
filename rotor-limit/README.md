# The charge of two weakly coupled Bose condensates on a lattice: the quantum-rotor limit

Arhan Canli

| file | content |
|---|---|
| `rotor-limit.pdf`, `rotor-limit.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | two separately written test programs with controls; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

This is a theorem about a lattice model of bosons, with the charging energy put in by hand and without dissipation. It does not describe the experiments on
superconducting circuits that were honoured by the Nobel Prize in Physics 2025.

## What the paper proves

Two islands of hard-core bosons with nearest-neighbour hopping on a periodic cubic lattice (L^3 = V sites each), temperature zero, any density rho
strictly between empty and full. n is the number of bosons that have moved from the second island to the first. A charging energy 4 E_C (n - n_g)^2 is put
in by hand. Bosons tunnel bond by bond through one plane with the amplitude J/(2 L^2) per bond. The islands grow; E_C, n_g and J stay fixed.

1. Theorem 2.1: S^+S^-/V^2 becomes sharp in the ground state of a large island, at the density rho_0 >= 0.09 rho(1 - rho) of the condensate.
   In states of bounded excess energy it has no weight above rho_0.
2. Theorem 2.2: the motion of all states that arise from the uncoupled ground state by finitely many tunnelling events converges to the motion of the
   quantum rotor 4 E_C (n - n_g)^2 - E_J cos(phi) with E_J = J rho_0.
3. Theorem 2.3: the lowest energy converges to that of the rotor, and the spectral measure of the charge n in the ground state converges weakly to that of
   the rotor in its ground state.
4. Proposition 2.4: the statement "the lowest energy levels converge to those of the rotor" is FALSE for these islands, because sound waves cost an energy
   that tends to zero: every fixed number of levels converges to the lowest one.
5. Proposition 2.5: 0 <= E(N+1) + E(N-1) - 2 E(N) <= C/V. The lower side is contained in an earlier paper of ours; the
   upper side is a known consequence of long-range order (Tian; Tasaki and Watanabe).
6. Proposition 2.6: with hopping between all pairs of sites of an island (a solvable variant with a gap) the statement on levels is true below the gap.

## Limits

- The charging energy is not derived from the Coulomb force, and it is held fixed while the islands grow.
- The total tunnelling strength J is held fixed, so the amplitude per bond falls like 1/L^2.
- The islands are periodic; the plane lies inside, there is no surface.
- A line of the rotor may consist of many levels at finite size; there is no bound on its width, and there are no rates of convergence.
- rho_0 is not computed. Three dimensions and temperature zero only.
- Lattice bosons: no electrons or pairs of electrons, no dissipation, no imposed current, no metastable state. The experiments honoured by the Nobel Prize
  in Physics 2025 have all of these; the paper does not treat them.
- One input is quoted: long-range order at every density, Corollary 2.3 of the paper in the folder `condensation-every-density`; its proof contains a finite
  inequality checked by computer programs. A version with a smaller constant has been checked by the proof assistant Lean 4.
- Nothing else in this paper has been checked by a proof assistant. No human specialist has reviewed the proofs. The search for earlier work was limited.

## Programs

The proofs of this paper use no computer, apart from the quoted input. The programs test identities and trends in floating point. They are no part of the proof.

| program | what it does |
|---|---|
| `small_islands.py` | two islands with nearest-neighbour hopping, 2 x 2 x 2 and 3 x 3 sites, without truncation; the fold, connectedness, one operator identity; with `control`: three false variants that must be refuted |
| `large_islands.py` | written separately: islands with hopping between all pairs of sites, up to 100000 sites with uniform tunnelling, up to 1728 sites with a contact; with `control`: a rotor with the wrong E_J, twice |
| `verify_all.sh` | runs everything |

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 logs    # seconds: reference logs only; last line LOGS COMPLETE
    sh programs/verify_all.sh python3         # about one minute, one thread, at most 200 MB; last line ALL VERIFIED

The programs run with `python3 -I`: numpy must be installed in that Python or in a virtual environment. The paper is compiled with
`tectonic rotor-limit.tex`.
