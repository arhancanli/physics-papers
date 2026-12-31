# Linear-in-temperature resistivity as T -> 0 in a lattice fermion Hamiltonian without random couplings, in an iterated limit of many colours and many bath levels

Paper: `linear-resistivity-many-colours.pdf` (source `linear-resistivity-many-colours.tex`), 31 December 2026.

**The question.** In some metals the electrical resistivity is proportional to the temperature T down to very low temperatures, unlike in an ordinary metal. Is there a Hamiltonian of electrons on a lattice, with fixed and uniform couplings, for which this can be proved?

**The result.** We write down such a Hamiltonian on the cubic lattice. No coupling constant is random, and all are the same at every site; they are fixed numbers up to the usual factors with the numbers of colours. In a limit of infinitely many colours and bath levels, taken in a fixed order, rho(T)/T tends to an explicit positive constant as T -> 0:

    rho(T)/T  ->  8 pi^(5/2) Jc^2 N0(0) / (7 zeta(3) J Phi(0)),     the same along the three axes.

Here 1/rho(T) is the conductivity per species of electrons, averaged over the frequencies |omega| <= d(T), where d(T) log(J/T)/T -> 0 and d(T) >= J exp(-c0/T) with a certain constant c0 > 0. For wider windows, T/log(J/T) << d(T) << T, the statement is false, and this is proved too.

**What it does not say.**
- The construction is artificial. At every site the electrons meet a bath of immobile fermions, arranged in levels. The lowest level scatters the electrons, and each level feels only the levels above it. The numbers of colours tend to infinity one after the other, then the volume, then the number of levels, and only then T -> 0. The electrons do not act back on the bath.
- A free top level acts on the next level like a static random matrix, but the limit does not depend on the top level. With a free top level the bath keeps the entropy (1/2) log 2 per bath fermion down to T = 0, against the third law. A small change of the top level avoids this (Section 10.2).
- The band of the electrons is half filled. Nothing is proved for a fixed number of colours as T -> 0. The coefficient depends on the couplings.
- It does not explain the linear resistivity of the cuprates or of any other material.

**What is new and what is not.** That electrons scattered by a bath of Sachdev-Ye-Kitaev type have a linear resistivity is known physics: Sachdev and Ye 1993; Parcollet and Georges 1999; Patel, McGreevy, Arovas and Sachdev 2018; Chowdhury, Werman, Berg and Senthil 2018, all with random couplings. New is a proof for a translation-invariant Hamiltonian without random couplings, with the constant. The convergence of the solution of the Sachdev-Ye-Kitaev equation to the conformal law is announced in a preprint of Shmalo (Zenodo 25610701 and 25635218, 24 and 25 December 2026), which uses results of Li, Tan and Yao (Zenodo 25228710); the proof here is independent of them. The detailed comparison and the places where we searched are in Section 1.4. HAL was not searched.

**How it is proved.** With many colours each level sees the levels above it as a Gaussian field, so that its Green function obeys an equation which is linear in the self-energy and has exactly one solution at every temperature. A monotone quantity shows that the levels converge to the solution of the Sachdev-Ye-Kitaev equation. A second inequality of the same kind gives its behaviour at low temperature. The spectrum of the bath on the real axis is controlled only by one bound in L^2; this is enough for the electrons.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are on paper)

    bash programs/verify.sh python3 OUTFOLDER

About two minutes, one thread, below 280 MB; numpy is needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `steps.py` | single steps of the proofs: thermal integrals, sine coefficients, the matrix with negative off-diagonal elements, the truncated inequality, the lemma on the tower; five controls that must fail |
| `model.py` | the Hamiltonian for few colours: conserved charge, current, symmetries (exact algebra), second order in J (exact diagonalisation); four controls that must fail |
| `tower.py` | distance between level j and the solution of the Sachdev-Ye-Kitaev equation for three temperatures and two top levels; six controls that must fail |
| `metal_a.py`, `metal_b.py` | rho/T and the scattering rate in the limit of infinitely many levels, by two methods (Fourier transformation; quadrature) |
| `compare.py` | compares both with each other and with the theorem; two controls that must fail; a damaged output must be refused |
| `verify.sh` | runs everything and checks the controls |
| `logs` | outputs of a complete run (31 December 2026), the source of all numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
