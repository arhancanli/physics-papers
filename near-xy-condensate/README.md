# Hard-core bosons on the cubic lattice with a sufficiently weak attraction or repulsion between neighbours form a Bose-Einstein condensate at zero temperature and every density

Arhan Canli

| file | content |
|---|---|
| `near-xy-condensate.pdf`, `near-xy-condensate.tex` | the paper and its source |
| `programs/` | the programs; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

Version 2, 24 December 2026.

## Changes in version 2

- **A correction on earlier work.** Version 1 named, for three dimensions at half filling and zero field, only the ranges 0 <= D < 0.29 and D = 1. This was incomplete.
  There the order has been known since 1988 and 1989 for all 0 <= D <= 1: K. Kubo and T. Kishi, Phys. Rev. Lett. 61, 2585; Y. Ozeki, H. Nishimori and Y. Tomita, J. Phys. Soc. Jpn. 58, 82;
  see the review of H. Tasaki, J. Stat. Phys. 174, 735 (2019), arXiv:1807.05847, Section 3. At zero field and 0 <= D <= 1 the paper adds nothing.
  What was read: the abstracts of the two papers and the section of the review; the two papers themselves were not opened.
- Section 12 is new: a corollary on electrons in a designed model, in which the hopping of pairs is put in by hand.
- Sections 10 and 11.3 say that the obstacle at D = 1 described there can be removed (separate paper).
- No theorem, proof or program of version 1 has changed.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

## What the paper proves

Bosons hop with amplitude 1 between neighbouring sites of the cubic lattice; no two of them share a site. Two bosons on neighbouring sites have the interaction energy 2D,
an attraction (D < 0) or a repulsion (D > 0). This is the spin-1/2 XXZ model in a uniform field mu, near its XY point D = 0.

1. For every mu_1 < 6 there are D_1, lambda_0, kappa > 0 and L_0 such that for |D| <= D_1, |mu| <= mu_1, L >= L_0 and a uniform source 1/V <= lambda <= lambda_0
   the ground state has <S+_x + S-_x> >= kappa and <S+_x S-_y> >= kappa^2/4 for all x != y, in periodic boxes with V = L^3 sites.
2. Let L tend to infinity and after that lambda to 0. Then the infinite system without source has a ground state with a condensate, of density at least kappa^2/4.
3. For every density rho strictly between 0 and 1 there is a D_2 > 0 such that for |D| <= D_2 the infinite system has a translation invariant ground state of density rho
   with a condensate. (Where the density jumps as a function of mu, if this happens, it may be a mixture of two such states.)
4. In every large box there is a state with this order whose total energy is at most one hopping energy above the minimum.

5. (Section 12.) In a designed model of electrons, in which pairs hop as a whole by a term of the Hamiltonian and a single electron hops only if the number of pairs does not change,
   there is a ground state of the infinite system with on-site pair order at every density between 0 and 2, for a sufficiently weak interaction between neighbours of either sign.
   This ground state contains no single electrons. Nothing is said about the Hubbard model.

In magnetic language: the order in the plane exists in every field below saturation, for a sufficiently small coupling of the third components, of either sign.

## Limits

- "Sufficiently weak" is meant literally. The proof gives no value for D_1. By a rough count the D_1 of this proof is below 2^(-10^9). It is a theorem about stability, not about a material.
- The order is proved in the infinite system. Nothing is proved about the ground state of a finite periodic box without source.
- Zero temperature only. Nothing about superfluid density, critical velocity or flow for D != 0.
- Not covered: the Heisenberg point D = 1 in a field, frustrated magnets, longer range. (For D = 1 slightly below saturation, order is a theorem of Mishra and Senthilkumar, see Credit.)
- It is not claimed that every ground state is ordered, or that the density cannot jump.
- The paper has not been reviewed by a specialist, and the new part of the proof has not been checked by a proof assistant.

## What it rests on

- A condensate for D = 0 at every density: folder `condensation-every-density` of the same collection. The form with the constant 0.01, which is enough here, has been checked in Lean 4.
- A finite inequality (Proposition A.6), certified by `certificate_1.py` and `certificate_2.c`.
- Everything else is proved in the paper. Appendix A repeats the proof of Theorem 2.3 of the folder `twist-every-density`.

## Credit

Half filling, zero field, 0 <= D <= 1: Dyson, Lieb and Simon; Kennedy, Lieb and Shastry; Kubo and Kishi; Ozeki, Nishimori and Tomita (see above). Electrons with pair hopping: Penson and Kolb;
de Boer, Korepin and Schadschneider; Montorsi and Campbell, who found exact ordered ground states on certain surfaces of the parameters.

The closest earlier result in three dimensions: A. Mishra and A. Senthilkumar, 16 December 2026, doi:10.5281/zenodo.25267559. For every repulsion D >= 0 they prove condensation at
sufficiently small density (or on a nearly full lattice), in the ground state of finite boxes without a source and at low temperature. This paper adds, for small |D| only, the other densities
and the attraction D < 0.

Order near the XY point on the square lattice: K. Misaki, 22 December 2026, doi:10.5281/zenodo.25539690, source files at github.com/takkyu2/square-xxz-lean. The use of sources in
half-planes, the tail bounds for the insertion and the exchange of particles (`insertion_moment`, `sparse_rate`, `exchange_tail`), the transport by exchanges and the plan to follow the interacting ground state over the scales are taken
from that work; the rotation of two copies is from doi:10.5281/zenodo.25408318 by the same author. Section 2.5 of the paper says what is different in three dimensions.

## Programs

| program | what it does | status |
|---|---|---|
| `certificate_1.py` | three lattice integrals and nine polynomial inequalities of Proposition A.6: upper sums, exact rational arithmetic | used in the proof |
| `certificate_2.c` | the same, written separately: another mesh, interval arithmetic with outward rounding | used in the proof |
| `tests_small.py` | tests of the exact lemmas on 76 small systems, with five false variants that must be refuted | test, floating point |
| `tests_large.py` | written separately: tests on 74 systems with 9 to 16 sites; couplings beyond the allowed range as control | test, floating point |
| `size_estimate.py` | the rough count of Section 11.2 | estimate |
| `verify_all.sh` | runs everything, with controls | |

The tests cannot reach the statements about large scales (Proposition 6.1 and Section 8).

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3      # about ten minutes, one thread, at most about 400 MB; needs a C compiler

The last line must be `ALL VERIFIED`. The programs run with `python3 -I`: numpy and scipy must be installed in that Python or in a virtual environment, not in the user's private folder.
