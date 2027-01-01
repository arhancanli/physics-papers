# Pair order survives the Gutzwiller projection when the certainly filled momenta form a thin set

Paper: `pair-order-thin-filled-sets.pdf` (source `pair-order-thin-filled-sets.tex`), 1 January 2027.

**The law in one sentence.** Take a paired (BCS) state on a periodic lattice and delete every configuration in which a site holds two electrons: long-range pair order survives at every mean density strictly between zero and one electron per site that a bounded fugacity reaches, as long as the momenta at which the paired state is certain to hold an electron form a thin set (points, curves in two dimensions, surfaces in three).

**Covered.** Every dimension, any number of bands, singlet, triplet and mixed pairs: gapped s-wave, extended s-wave with lines of zeros, d-wave with its node lines and any Fermi surface, d + id on the triangular lattice, p-wave. For one band of singlet pairs every mean density between 0 and 1 is reached under a mild condition. A section treats partial projection.

**For whom.** For groups that use projected states as trial states: whether the order survives the limit of a large lattice (given mean density, open number of electrons) can be read from the momenta where the gap vanishes inside the Fermi sea. Its strength still has to be computed.

**What is not shown.** The law is about a state; no Hamiltonian and no material is named, and nothing is said about stiffness or a critical temperature. Order is the mean over all distances. The number of electrons is open. The proved constants are tiny. A projected normal Fermi sea is not covered: there the proof gives nothing, as it must.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about a minute, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/exact_sums.py` tests the identities and inequalities by exact sums on 9 and 10 sites, with controls that have to fail; `programs/constants.py` evaluates the constants for the d-wave state.

The proofs in this paper were made by AI systems; no human specialist has checked them.
