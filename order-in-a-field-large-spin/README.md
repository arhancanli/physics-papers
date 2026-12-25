# Order in a field without reflection positivity: antiferromagnets of very large spin and lattice pairs with long hops

Arhan Canli, version 2, 26 December 2026 (version 1: 25 December 2026). This folder: https://github.com/arhancanli/physics-papers/tree/main/order-in-a-field-large-spin

| file | content |
|---|---|
| `order-in-a-field-large-spin.pdf`, `order-in-a-field-large-spin.tex` | the paper and its source |
| `programs/` | the programs; reference logs in `programs/logs/`; `requirements.txt` |
| `verify.sh` | runs everything, with controls that must be refused |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs and the programs were made by AI systems; no human specialist has checked them.

## Limits, before the results

- The parameters are far from real materials. Spins of atoms are below 10; the proof needs spins in the thousands, or hops over 35 to 107 lattice spacings (4 * 10^5 to 10^7 partners of every site), or hundreds of millions of dimensions.
  These numbers are artefacts of the proof.
- Zero temperature only.
- Electrons only through the strong-coupling limit: the attraction U tends to infinity before the size of the system does. Nothing is proved here for the Hubbard model at a finite U in an infinite system, and nothing for the plain attractive Hubbard model with nearest-neighbour hopping.
- The order is proved with a weak uniform source; the size tends to infinity, after that the source to zero. Nothing is claimed about a finite box without source or about every ground state.
- Open: spin 1/2 with nearest neighbours on the cubic lattice, in fields that are neither small nor close to saturation; equivalently the strong-coupling pairs of the attractive Hubbard model with nearest-neighbour hopping at intermediate densities; electrons at a finite U away from half filling.

## What the paper proves

1. **Heisenberg antiferromagnet, nearest neighbours, cubic lattice, uniform field h, T = 0.** There is long-range order orthogonal to the field (h_sat = 12 S in units of the exchange constant)

   | field up to | spin S at least | in version 1 |
   |---|---|---|
   | 0 (known for every spin, by mirrors) | 6000 | 1,650,000 |
   | 0.5 h_sat | 8500 | 2,300,000 |
   | 0.8 h_sat | 19000 | 9,250,000 |
   | 0.9 h_sat | 39000 | 9,250,000 |

   With zeta = <S^3>/S and m = (staggered moment orthogonal to the field)/S: m^2 >= 1 - zeta^2 - k/S and |zeta - h/h_sat| <= (k/2S)^(1/2), where k = 8.1 for S <= 3,000,000 and k = 42 for larger S.
2. **Pairs with hopping of range R on the cubic lattice, with the repulsion of the strong-coupling limit of the attractive Hubbard model.** A condensate of density at least rho(1-rho) - delta/4

   | density rho | range R at least | partners per site at this R | delta | in version 1 |
   |---|---|---|---|---|
   | 1/2 | 35 | 357,910 | 0.0019 | 419 |
   | 0.27 to 0.73 | 39 | 493,038 | 0.0014 | 419 |
   | 0.11 to 0.89 | 53 | 1,225,042 | 0.0006 | 999 |
   | 0.06 to 0.94 | 69 | 2,685,618 | 0.0003 | 999 |
   | 0.025 to 0.975 | 107 | 9,938,374 | 0.00007 | 999 |
3. **The same pairs with nearest neighbours only, in dimension d >= d_0(rho).** d_0 is not computed; the proof cannot start below d = 4 * 10^8. Unchanged.
4. A remark: in a designed model of electrons with a second orbital and one tuned on-site ratio the repulsion between neighbouring pairs disappears in second order. Again U tends to infinity before the size. Unchanged.

## Changes in version 2

- The thresholds for the spin and for the range are smaller by factors of 230 to 490 (spin) and of 9 to 19 (range). The error 42/S becomes 8.1/S for S up to 3 million.
- New proof for these parameters, complete in Sections 4.4, 5 and 6: one step to all joined cells and exact resistances of a grid; a net of accepting cells; a row of identical particles that shifts by one place.
- The proof of version 1 is now Section 8. It is still needed for all larger S and R without an upper limit, and Section 9 (high dimension) uses its formulas.
- New programs `geometry.py`, `conditions.py`, `conditions_2.c`, `tests_3.py`; the older programs are unchanged except for the section numbers in their comments and in the names of two tests.
- Limits, credit and open questions are brought up to date. No statement of version 1 is withdrawn.

## Credit

- **Earlier, at zero field:** A. Mishra and A. Senthilkumar proved order at large spin without reflection positivity, with couplings that may differ from bond to bond: for d >= 3, also at low temperature
  (19 December 2026, doi:10.5281/zenodo.25419298), and for the ground state on the square lattice (22 December 2026, doi:10.20944/preprints202612.2373.v1). The plan "large spin on finitely many scales by comparison with
  product states, then an argument over all larger scales" is theirs. The present paper adds the field and explicit numbers; it does not have irregular couplings or positive temperature.
- **Earlier, electrons at large finite U and half filling** (nearest neighbours, ground state, d >= 3): A. Mishra and A. Senthilkumar, arXiv:2612.23527 (13 December 2026).
- Mirrors: Dyson, Lieb and Simon 1978; Kennedy, Lieb and Shastry 1988. Order and symmetry breaking: Koma and Tasaki 1993. Classical limit of quantum spins: Lieb 1973.
- Half-planes and the tail bounds for insertion and exchange: K. Misaki, doi:10.5281/zenodo.25539690; Asano 1970; Suzuki and Fisher 1971; Lieb and Sokal 1981. Negative dependence: Brändén 2007; Borcea, Brändén and Liggett 2009.
- Without the coupling of the third components (D = 0), every density: https://github.com/arhancanli/physics-papers/tree/main/condensation-every-density (23 December 2026);
  Y. S. Abylkairov, doi:10.5281/zenodo.25592457; Y. Shmalo, doi:10.5281/zenodo.25616703 (24 December 2026).
- Tools for the induction: https://github.com/arhancanli/physics-papers/tree/main/near-xy-condensate and https://github.com/arhancanli/physics-papers/tree/main/order-in-a-small-field

## How to run the programs (this does not verify the proofs)

| program | what it does | status |
|---|---|---|
| `geometry.py` | the resistance numbers r_T with an error bound, the sign of Phi and the weight 17, in exact integer arithmetic | used in the proof |
| `conditions.py` | Proposition 6.3 in ball arithmetic with outward rounding (python-flint), tables from `tables.txt`; `chain`: all sizes up to the range of Section 8 | used in the proof |
| `conditions_2.c` | the nine rows of Proposition 6.3 again, written separately, double precision without error control | comparison, not a part of the proof |
| `constants_1.py` | the conditions of Lemma 8.2 for the five parameter sets of Proposition 8.3, interval arithmetic with outward rounding (mpmath) | used in the proof |
| `constants_2.py` | written separately: condition (C1) summed scale by scale, ball arithmetic | second certificate, for the smallest M of each set |
| `second_orbital.py` | the second-order Hamiltonian of Section 10 in rational arithmetic | exact check |
| `tests_1.py`, `tests_2.py` | the lemmas of Sections 4.2, 4.3 and formulas (5.6), (5.7) on small systems by exact diagonalisation; written separately | test, floating point |
| `tests_3.py` | the lemmas of Sections 4.4 and 5 on small systems and small grids | test, floating point |
| `size_estimate.py` | Section 9.4 and the energy of a density wave | estimate, floating point |

What rests on floating point without an error bound: nothing in the proof. The tables and the approximate solutions were found in floating point, but they are only accepted after a check in ball or integer arithmetic.
Every program except the last has a mode `control`, in which it must refuse or refute wrong input. The small systems do not test the induction over all scales (Sections 6, 8 and 9).

    python3 -m pip install -r programs/requirements.txt
    sh verify.sh python3          # about six minutes, one thread, about 100 MB; needs a C compiler (cc)
    sh verify.sh python3 quick    # about one minute, without the intervals and the C program

The last line must be `ALL VERIFIED` (with `quick`: `QUICK CHECK PASSED, NOT EVERYTHING WAS RUN`); it concerns the numerical conditions, the tests and the checksums, not the proofs. The programs run with `python3 -I`: the packages must be installed in that Python or in a virtual environment.
