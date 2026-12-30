# Order in a field without reflection positivity: antiferromagnets of very large spin and lattice pairs with long hops

Arhan Canli, version 3, 30 December 2026 (version 1: 25 December 2026, version 2: 26 December 2026). This folder: https://github.com/arhancanli/physics-papers/tree/main/order-in-a-field-large-spin

| file | content |
|---|---|
| `order-in-a-field-large-spin.pdf`, `order-in-a-field-large-spin.tex` | the paper and its source |
| `programs/` | the programs; reference logs in `programs/logs/`; `requirements.txt` |
| `verify.sh` | runs everything, with controls that must be refused |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs and the programs were made by AI systems; no human specialist has checked them.

## In plain words

In an antiferromagnet neighbouring magnetic moments prefer opposite directions. *Order* means that this alternation holds through the whole crystal, however large it is, and not only between close neighbours. A uniform magnetic field pulls all moments towards its own direction. At the *saturation field* (h_sat) and above it all of them are parallel to the field, and nothing alternates any more. Below it the parts of the moments orthogonal to the field should still alternate. Experiments see this. For quantum spins a proof is difficult, because the classical method compares the two halves of the crystal by a mirror (reflection positivity), and a field destroys this symmetry. This paper proves the order in a field without mirrors, for very large spins.

The same mathematics describes pairs of electrons that hop on a lattice. The order is then a condensate of pairs, and the field fixes their density.

## Limits, before the results

- The parameters are far from real materials. The spins of magnetic ions are at most 7/2; the proof needs spin 100 or more, or hops over 13 to 33 lattice spacings (2 * 10^4 to 3 * 10^5 partners of every site), or hundreds of millions of dimensions.
  These numbers are artefacts of the proof.
- Zero temperature only.
- Open: spin 1/2 with nearest neighbours on the cubic lattice, in fields that are neither small nor close to saturation; equivalently the strong-coupling pairs of the attractive Hubbard model with nearest-neighbour hopping at intermediate densities; and electrons at a finite U at such densities.
- Electrons only through the strong-coupling limit: the attraction U tends to infinity before the size of the system does. Nothing is proved here for the Hubbard model at a finite U in an infinite system, and nothing for the plain attractive Hubbard model with nearest-neighbour hopping. (Others have proofs for that model at large finite U: at half filling, and since 29 December 2026 at low density; see Credit.)
- The order is proved with a weak uniform source; the size tends to infinity, after that the source to zero. Nothing is claimed about a finite box without source or about every ground state. The size from which on the statements with a source hold is not computed and astronomically large.

## What the paper proves

1. **Heisenberg antiferromagnet, nearest neighbours, cubic lattice, uniform field h, T = 0.** There is long-range order orthogonal to the field (h_sat = 12 S in units of the exchange constant)

   | field up to | spin S at least | in version 2 | in version 1 |
   |---|---|---|---|
   | 0.57 h_sat | 100 | 8500 (0.5 h_sat) | 2,300,000 (0.5 h_sat) |
   | 0.8 h_sat | 180 | 19000 | 9,250,000 |
   | 0.9 h_sat | 400 | 39000 | 9,250,000 |
   | 0.96 h_sat | 1300 | - | - |

   With zeta = <S^3>/S and m = (staggered moment orthogonal to the field)/S: m^2 >= 1 - zeta^2 - 0.89/S and |zeta - h/h_sat| <= (0.445/S)^(1/2). (At zero field order is known for every spin, by mirrors.)
2. **Pairs with hopping of range R on the cubic lattice, with the repulsion of the strong-coupling limit of the attractive Hubbard model.** A condensate of density at least rho(1-rho) - delta/4

   | density rho | range R at least | partners per site at this R | delta | in version 2 | in version 1 |
   |---|---|---|---|---|---|
   | 0.248 to 0.752 (contains 1/4) | 13 | 19,682 | 0.0043 | 39 (0.27 to 0.73) | 419 |
   | 0.116 to 0.884 | 17 | 42,874 | 0.0020 | 53 | 999 |
   | 0.062 to 0.938 | 21 | 79,506 | 0.0011 | 69 | 999 |
   | 0.026 to 0.974 | 33 | 300,762 | 0.0003 | 107 | 999 |

   The number delta belongs to the smallest R of the row; for larger R it is 1.45/n^3 with n = floor((R+1)/2).

   Every density in these intervals occurs for some chemical potential, which is known only within limits.
3. **The same pairs with nearest neighbours only, in dimension d >= d_0(rho).** d_0 is not computed; the proof cannot start below d = 4 * 10^8. Unchanged.
4. A remark: in a designed model of electrons with a second orbital and one tuned on-site ratio the repulsion between neighbouring pairs disappears in second order. Again U tends to infinity before the size. Unchanged.

## Changes in version 3

- All thresholds for the spin and for the range are smaller, by a factor of about 85 to 105 (spin) and of 3 (range). The error 8.1/S becomes 0.89/S. Density 1/4 is included for R >= 13, half of the saturated magnetisation for S >= 100. Fields up to 96 per cent of saturation for the magnet are new.
- New proof of these results (Sections 5 to 9). It carries one number, the response of a single cell, through the induction and prescribes the flow of an additional particle on all scales at once. The proofs of versions 1 and 2 for these results are removed.
- The torus may have any size from some L_0 on (even in the case of the magnet); L_0 is no longer explicit. Any strength of the source from V^(-1/2) on is allowed.
- One evaluation per row of the table covers all larger S or R (Lemma 9.2). New programs `certificate_1.py`, `certificate_2.py`, `certificate_3.py`, `tests_3.py`, `tests_4.py`; the programs of version 2 for the older conditions (`geometry.py`, `conditions.py`, `conditions_2.c`, `constants_1.py`, `constants_2.py` and the older `tests_3.py`) are removed; they are in the history of this folder.
- Result 3 and its proof are unchanged; the tools that it needs from version 1 are now in Section 10.1. No theorem of the older versions is withdrawn; they are in the history of this folder.
- The remark of the older versions that electrons at a finite attraction away from half filling are open is out of date: K. Misaki published a proof at low density on 29 December 2026. Section 2.4 compares it with this paper.

## Credit

- **Earlier, at zero field:** A. Mishra and A. Senthilkumar proved order at large spin without reflection positivity, with couplings that may differ from bond to bond: for d >= 3, also at low temperature
  (19 December 2026, doi:10.5281/zenodo.25419298), and for the ground state on the square lattice (22 December 2026, doi:10.20944/preprints202612.2373.v1). The plan "large spin on finitely many scales by comparison with
  product states, then an argument over all larger scales" is theirs. The present paper adds the field and explicit numbers; it does not have irregular couplings or positive temperature.
- **Earlier, electrons at large finite U and half filling** (nearest neighbours, ground state, d >= 3): A. Mishra and A. Senthilkumar, arXiv:2612.23527 (13 December 2026); at low positive temperature: D. Goel, doi:10.5281/zenodo.25349471 (17 December 2026).
- **Later than versions 1 and 2, spin 1/2 and electrons, with proofs in Lean:** K. Misaki, https://github.com/takkyu2/doped-spin-half-3d-xy-lean (28 December 2026: hopping without repulsion, every field below saturation, zero and low positive temperature) and
  https://github.com/takkyu2/attractive-hubbard-pairing-lean (29 December 2026: attractive Hubbard model with nearest neighbours, large finite U, low density, low positive temperature). They do not contain large spin, long hops or the full repulsion at densities that are not low; this paper does not contain their results.
- Mirrors: Dyson, Lieb and Simon 1978; Kennedy, Lieb and Shastry 1988. Order and symmetry breaking: Koma and Tasaki 1993. Classical limit of quantum spins: Lieb 1973.
- Half-planes and the tail bounds for insertion and exchange: K. Misaki, doi:10.5281/zenodo.25539690; Asano 1970; Suzuki and Fisher 1971; Lieb and Sokal 1981. Negative dependence: Brändén 2007; Borcea, Brändén and Liggett 2009. The lattice integral of the simple cubic lattice: Watson 1939; Glasser and Zucker 1977.
- Without the coupling of the third components (D = 0), every density: https://github.com/arhancanli/physics-papers/tree/main/condensation-every-density (23 December 2026);
  Y. S. Abylkairov, doi:10.5281/zenodo.25592457; Y. Shmalo, doi:10.5281/zenodo.25616703 (24 December 2026).
- Tools for the induction: https://github.com/arhancanli/physics-papers/tree/main/near-xy-condensate and https://github.com/arhancanli/physics-papers/tree/main/order-in-a-small-field

## How to run the programs (this does not verify the proofs)

| program | what it does | status |
|---|---|---|
| `certificate_1.py` | Proposition 9.4: the numerical condition for the twelve rows of `rows.txt`, for whole intervals of the magnetisation, in decimal intervals with outward rounding and exact rational lattice sums | used in the proof |
| `certificate_2.py` | the same conditions in ball arithmetic (python-flint), with G_0 from the Gamma function and lattice sums from Fourier sums | second certificate |
| `certificate_3.py` | the same conditions again, and all larger S and R in intervals up to very large values instead of Lemma 9.2; written by another author (an AI agent) from the text alone, without knowledge of the other two programs | third certificate, independent program |
| `second_orbital.py` | the second-order Hamiltonian of Section 11 in rational arithmetic | exact check |
| `tests_1.py`, `tests_2.py` | the lemmas of Section 4 and formulas (4.5), (4.6) on small systems by exact diagonalisation; written separately | test, floating point |
| `tests_3.py` | the complete flow of Sections 6 and 7 on 17 small systems, hop by hop; Lemma 7.2 with both parts | test, floating point |
| `tests_4.py` | the counting facts of Sections 6 to 8, by enumeration and on random patterns | test, exact arithmetic |
| `size_estimate.py` | Section 10.5 and the energy of a density wave | estimate, floating point |

What rests on floating point without an error bound: nothing in the proof, except that `certificate_2.py` computes its lattice sums in double precision with an allowance of 1e-9 (`certificate_1.py` and `certificate_3.py` compute them exactly).
Every program except the last has a mode `control`, in which it must refuse or refute wrong input. The programs check the numbers, not the list of costs in Section 8, which is a part of the proof. (The first version of `certificate_3.py` had lost two costs; the comparison with the other programs exposed it. A program that accepts proves nothing about the text; the agreement of separately written programs is the evidence.) The small systems test the algebra and the counting, not the size of the probabilities.

    python3 -m pip install -r programs/requirements.txt
    sh verify.sh python3          # four to eight minutes, one thread, up to about 500 MB of memory
    sh verify.sh python3 quick    # two to three minutes, without the other two certificates and the exact tests of the flow

The last line must be `ALL VERIFIED` (with `quick`: `QUICK CHECK PASSED, NOT EVERYTHING WAS RUN`); it concerns the numerical conditions, the tests and the checksums, not the proofs. The programs run with `python3 -I`: the packages must be installed in that Python or in a virtual environment.
