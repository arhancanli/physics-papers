# A spin 1/2 coupled weakly to a chain of electrons: its local susceptibility at low temperature lies between exp(c/J) and exp(C log(2/J)/J)

| file | content |
|---|---|
| `kondo-weak-coupling.pdf`, `kondo-weak-coupling.tex` | the paper (version 1) and its source |
| `programs/` | small tests (Section 11 of the paper), reference logs, a comparison of the logs with the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

**Status.** The proofs and their checks were made by AI systems. No human specialist has checked them. They are proofs on paper;
they were not reviewed by a journal and not verified by a proof assistant.

## What the paper proves

The model: one spin 1/2 is coupled by an isotropic antiferromagnetic exchange J > 0 to the end of a half-infinite chain, or to one site of an infinite ring,
of electrons with nearest-neighbour hopping and no other interaction (the Kondo Hamiltonian for a lattice band). The Fermi energy is any number inside the band.
The length goes to infinity before anything else. There are constants c, C, J_0 > 0 such that

1. chi_loc(T) >= c min(1/T, exp(c/J)) for 0 < J <= J_0 and all T <= 1;
2. chi_loc(T) <= exp(C log(2/J)/J) for 0 < J <= 1 and all T <= 1, and the correlation of the spin in imaginary time is at most exp(C log(2/J)/J)/(1+tau)^2;
3. |4 <S^z(tau) S^z> - 1| <= C J^2 log(e/T) as long as |J| log(e/T) <= c.

Here chi_loc(T) is the response of the spin to a field that acts on this spin alone. So the scale of temperature below which the electrons screen
the spin is exponentially small in 1/J, up to a logarithm in one of the two bounds. Our earlier upper bound was exp(C/J^2) (folder `kondo-bounded-susceptibilities`).

## Limits

- The constants c and C are not computed. The expected law exp(1/(rho_0 J)), with the density of states rho_0, is not proved.
- The logarithm in statement 2 is probably not there in reality. The paper states the open inequality for free electrons that would help to remove it.
- The limit of chi_loc(T) for T -> 0 is not shown to exist. Nothing is proved about universality.
- The length goes to infinity first. Nothing is said about short chains or rings.
- Not treated: the response to a uniform field at this rate, an upper bound for J < 0, several channels, specific heat, resistivity, the Wilson ratio, other bands, real metals.
- The paper uses numbered statements of the paper in the folder `kondo-bounded-susceptibilities`.

## Credit

For the ring at half filling, statement 3 is contained in a proof by Q. Qian (Physics Commons, issue 5931, 23 December 2026). The proof here is a different one and covers
every filling and the end of a half chain. The device of the marked electron cycle in Section 10 is taken from there. The picture of flips against their electronic cost is due to
Anderson, Yuval and Hamann (1970); see Section 12 for the long-range Ising model and for all other sources.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # a few minutes, each program below 100 MB: runs everything again; last line: ALL TESTS PASSED

| program | content |
|---|---|
| `path_weights.py` | weights of paths by determinants: the flip inequality; the overlap formula and its power of the length |
| `many_body.py` | the flip inequality with many-body matrices, written separately; spin factors of loops |
| `one_loop.py` | the correlation of the spin on 3 sites against the lowest order in J |
| `low_temperature.py` | free-electron inputs of the lower bound for all temperatures |
| `cloud.py` | exact ground states of 7 and 9 sites: screening and the lower bound (20) |
| `pair_inequality.py` | a numerical look at the open inequality (3) |
| `renormalisation.py` | numerical renormalisation: the scale of screening, Table 1 |
| `check_paper.py` | compares the numbers of the paper with the logs |

The programs use floating-point numbers without error bounds. They test inequalities on small systems and are no part of the proofs.
The paper was compiled with tectonic (`tectonic kondo-weak-coupling.tex`).
