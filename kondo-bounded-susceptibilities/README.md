# The local susceptibility of a spin 1/2 coupled to a chain of electrons stays bounded as T -> 0, for every antiferromagnetic coupling and every filling inside the band

| file | content |
|---|---|
| `kondo-bounded-susceptibilities.pdf`, `kondo-bounded-susceptibilities.tex` | the paper (version 1) and its source |
| `programs/` | programs for the tests and tables (Sections 13 and 14), reference logs, a comparison of the logs with the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

In short, the limits: the bounds hold after the length went to infinity, not at fixed length; they are bounds and not limits as T -> 0; the constant is far larger than
expected; no screening temperature and no Wilson ratio is derived; the model is a chain of free electrons with one spin, not a real metal; the proof is on paper only.

## What the paper proves

The model: one spin 1/2 is coupled by an isotropic exchange J to the end of a half-infinite chain, or to one site of an infinite chain, of electrons with
nearest-neighbour hopping and no other interaction (the lattice Kondo Hamiltonian). For every antiferromagnetic J > 0, after the length went to infinity:

1. For every Fermi energy inside the band the imaginary-time correlation of the spin at temperature T = 1/beta <= 1 is at most C_J/(1+tau)^2 for tau <= beta/2,
   with a constant that does not depend on T. So the local susceptibility stays bounded as T -> 0.
2. At half filling the impurity contribution to the susceptibility in a uniform field stays bounded as T -> 0.
3. The same two statements (the second one again at half filling of the band) hold for the Anderson impurity in this band, for every repulsion U >= 0, every level energy and every hybridisation different from zero.
4. For J <= 1 the constant is at most exp(C/J^2).

## Limits

- The length goes to infinity before the temperature goes to zero. At fixed length the bounds fail: `programs/rings.py` shows it for rings of 6 and 10 sites.
- The existence of the limits T -> 0 is not proved, and no lower bound for the correlation.
- The expected exponential law exp(1/(rho_0 J)) for the constant (rho_0: density of states at the site of the impurity) is not proved, neither as an upper nor as a lower bound.
- The bound in a uniform field is proved at half filling only.
- Not treated: Wilson ratio, specific heat, resistivity, J < 0, several channels, other bands, interacting electrons, real metals.
- For the Anderson impurity with small U the result may follow from older work on small perturbations of a free Fermi gas (Botvich and Malyshev 1983,
  Aizenstadt and Malyshev 1987); these papers could not be opened. The paper does not call this case new.
- The proof is on paper. It was checked internally; it has not been reviewed by a journal and is not verified by a proof assistant. The search for earlier work was limited.

The logarithmic twist is the method of McBryan and Spencer (1977). The order of the world lines and the comparison with free impurities are taken from a public text
by Y. Sultan Abylkairov on the Anderson impurity in a flat band (Physics Commons, issue 6350, 24 December 2026). The related paper in the folder `kondo-screening`
treats temperature zero, half filling and a field on the spin alone; its theorem is not implied by the present one.

## How to run the programs

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # about two minutes, each program below 100 MB: runs everything again; last line: ALL VERIFIED

| program | content |
|---|---|
| `small_systems.py` | exact diagonalisation of small chains (program one): comparison with free electrons, twisted trace inequality, scattering amplitude; Kondo and Anderson impurity |
| `second_tests.py`, `ordered_basis.py` | the same inequalities, written separately, with random parameters and with controls in which a hypothesis is violated; twisted trace in a transverse field; chain rule for the uniform field |
| `slow_fields_one.py`, `slow_fields_two.py` | two separate programs for slowly varying fields: local Green function and free energy of the electrons on long chains |
| `rings.py` | exact spectra of rings of fixed length: the bounds fail there |
| `renormalisation.py` | numerical renormalisation: local and impurity susceptibility as functions of the temperature; control J = -1 |
| `thermal_chain.py` | thermal state of 20 sites as a matrix product; control J = -1 |
| `common.py` | helpers |
| `check_paper.py` | compares the tables and numbers of the paper with the logs |

The programs use floating-point numbers without error bounds. They test the inequalities and illustrate the theorems; they are no part of the proofs.
The paper was compiled with tectonic (`tectonic kondo-bounded-susceptibilities.tex`).
