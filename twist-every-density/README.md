# Hard-core bosons on the cubic lattice at zero temperature: at every density a fixed phase twist costs energy of order L

Arhan Canli

| file | content |
|---|---|
| `twist-every-density.pdf`, `twist-every-density.tex` | the paper and its source |
| `programs/` | the programs; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

Version 2, 24 December 2026. New in version 2: the remark in Section 12 that the two copies must carry the same Hamiltonian was wrong and is corrected; it was not used in any proof. The theorems, their proofs and the programs are unchanged.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

## What the paper proves

Bosons hop with amplitude 1 between neighbouring sites of a periodic cubic lattice of side L; no two of them share a site (spin-1/2 quantum XY model in a uniform field). E_N(phi) is the ground state energy of N particles when the boundary condition is twisted by the angle phi; rho = N/L^3.

1. For 0 < rho_1 < 1/2 there is a size L_0(rho_1) such that for all L >= L_0, all N with rho_1 <= rho <= 1 - rho_1 and all |phi| <= pi

       E_N(phi) - E_N(0) >= rho^2 (1 - rho)^2 phi^2 L / 1250.

   The same with another constant at every fixed chemical potential mu with |mu| < 6, and for twists in all three directions at once.
2. Every translation invariant state whose energy per site is close enough to the minimum has at least the density rho (1 - rho)/25 of particles with small wave vectors (rho <= 1/2).
3. In every dimension d >= 2 a bound of order phi^2 L^(d-2) follows if all translation invariant states of minimal energy density have a condensate, with one positive lower bound for its density. For d = 2 this hypothesis is not proved in the paper.

## Limits

- Zero temperature and three dimensions.
- The constant is far below the true stiffness: 0.00005 at half filling, where 0.145 is proved for large even L and linear spin-wave theory (not rigorous) suggests about 0.26.
- L_0 exists but is not computed.
- Nothing about a magnetic field with an energy of its own away from half filling.
- Nothing about flow, persistent currents or a critical velocity.
- Nothing in this paper has been checked by a proof assistant.

## Programs

| program | what it does | status |
|---|---|---|
| `certificate_1.py` | three lattice integrals and nine polynomial inequalities of Proposition 10.2: upper sums, exact rational arithmetic | used in the proof |
| `certificate_2.c` | the same, written separately: another mesh, interval arithmetic with outward rounding | used in the proof |
| `certificate_3.py` | the same a third time: other coordinates, rational intervals | check |
| `tests_small.py` | tests of the exact lemmas on small systems, with five false variants that must be refuted | test, floating point |
| `verify_all.sh` | runs everything, with controls | |

The sums for the integrals are computed in double precision with an outward allowance; the margins are at least 0.000007 for program 1 and larger for the others, the allowance is 1e-9 (relative) or less.

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3      # about three minutes, one thread, about 300 MB; needs a C compiler

The last line must be `ALL VERIFIED`. The script stops with `FAILED` if Python or numpy does not start. The programs run with `python3 -I`: numpy must be installed in that Python or in a virtual environment, not in the user's private folder.
