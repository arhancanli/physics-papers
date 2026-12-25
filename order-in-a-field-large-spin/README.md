# Order in a field without reflection positivity: antiferromagnets of very large spin and lattice pairs with long hops

Arhan Canli, 25 December 2026. This folder: https://github.com/arhancanli/physics-papers/tree/main/order-in-a-field-large-spin

| file | content |
|---|---|
| `order-in-a-field-large-spin.pdf`, `order-in-a-field-large-spin.tex` | the paper and its source |
| `programs/` | the programs; reference logs in `programs/logs/`; `requirements.txt` |
| `verify.sh` | runs everything, with controls that must be refused |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs and the programs were made by AI systems; no human specialist has checked them.

## Limits, before the results

- The parameters are gigantic: spin in the millions, hops over hundreds of lattice spacings, or hundreds of millions of dimensions. These numbers are artefacts of the proof.
- Zero temperature only.
- Electrons only through the strong-coupling limit: the attraction U tends to infinity before the size of the system does. Nothing is proved here for the Hubbard model at a finite U in an infinite system.
- The order is proved with a weak uniform source; the size tends to infinity, after that the source to zero. Nothing is claimed about a finite box without source or about every ground state.
- Open: spin 1/2 with nearest neighbours on the cubic lattice, in fields that are neither small nor close to saturation; equivalently the strong-coupling pairs of the attractive Hubbard model with nearest-neighbour hopping at intermediate densities; electrons at a finite U away from half filling.

## What the paper proves

1. **Heisenberg antiferromagnet, nearest neighbours, cubic lattice, uniform field h, T = 0.** For spin S >= 9,250,000 and |h| <= 0.9 h_sat (h_sat = 12 S in units of the exchange constant)
   there is long-range order orthogonal to the field. With zeta = <S^3>/S and m = (staggered moment orthogonal to the field)/S: m^2 >= 1 - zeta^2 - 42/S and |zeta - h/h_sat| <= (21/S)^(1/2).
   For |h| <= 0.5 h_sat the spin S >= 2,300,000 is enough, for h = 0 the spin S >= 1,650,000.
2. **Pairs with hopping of range R on the cubic lattice, with the repulsion of the strong-coupling limit of the attractive Hubbard model.** A condensate of density at least rho(1-rho) - 0.0000125
   at every density rho in [0.025, 0.975] if R >= 999 (7.99 * 10^9 partners per site), and in [0.26, 0.74] if R >= 419 (5.91 * 10^8 partners per site).
3. **The same pairs with nearest neighbours only, in dimension d >= d_0(rho).** d_0 is not computed; the proof cannot start below d = 4 * 10^8.
4. A remark: in a designed model of electrons with a second orbital and one tuned on-site ratio the repulsion between neighbouring pairs disappears in second order. Again U tends to infinity before the size.

## Credit

- **Earlier, at zero field:** A. Mishra and A. Senthilkumar proved order at large spin without reflection positivity, with couplings that may differ from bond to bond: for d >= 3, also at low temperature
  (19 December 2026, doi:10.5281/zenodo.25419298), and for the ground state on the square lattice (22 December 2026, doi:10.20944/preprints202612.2373.v1). The plan "large spin on finitely many scales by comparison with
  product states, then an argument over all larger scales" is theirs. The present paper adds the field and explicit numbers; it does not have irregular couplings or positive temperature.
- **Earlier, electrons at large finite U and half filling** (nearest neighbours, ground state, d >= 3): A. Mishra and A. Senthilkumar, arXiv:2612.23527 (13 December 2026).
- Mirrors: Dyson, Lieb and Simon 1978; Kennedy, Lieb and Shastry 1988. Order and symmetry breaking: Koma and Tasaki 1993. Classical limit of quantum spins: Lieb 1973.
- Half-planes and the tail bounds for insertion and exchange: K. Misaki, doi:10.5281/zenodo.25539690; Asano 1970; Suzuki and Fisher 1971; Lieb and Sokal 1981.
- Without the coupling of the third components (D = 0), every density: https://github.com/arhancanli/physics-papers/tree/main/condensation-every-density (23 December 2026);
  Y. S. Abylkairov, doi:10.5281/zenodo.25592457; Y. Shmalo, doi:10.5281/zenodo.25616703 (24 December 2026).
- Tools for the induction: https://github.com/arhancanli/physics-papers/tree/main/near-xy-condensate and https://github.com/arhancanli/physics-papers/tree/main/order-in-a-small-field

## How to run the programs (this does not verify the proofs)

| program | what it does | status |
|---|---|---|
| `constants_1.py` | the conditions of Lemma 6.1 for the five parameter sets of Proposition 6.2, interval arithmetic with outward rounding (mpmath) | used in the proof |
| `constants_2.py` | written separately: condition (C1) summed scale by scale, ball arithmetic (python-flint) | second certificate, for the smallest M of each set |
| `second_orbital.py` | the second-order Hamiltonian of Section 9 in rational arithmetic | exact check |
| `tests_1.py`, `tests_2.py` | the lemmas of Section 4 and formulas (5.3), (5.4) on small systems by exact diagonalisation; written separately | test, floating point |
| `size_estimate.py` | Section 8.4 and the energy of a density wave | estimate, floating point |

Every program except the last has a mode `control`, in which it must refuse or refute wrong input. The small systems do not test the induction over all scales (Sections 5 and 8).

    python3 -m pip install -r programs/requirements.txt
    sh verify.sh python3        # about fifteen seconds, one thread, about 90 MB

The last line must be `ALL VERIFIED`; it concerns the numerical conditions, the tests and the checksums, not the proofs. The programs run with `python3 -I`: the packages must be installed in that Python or in a virtual environment.
