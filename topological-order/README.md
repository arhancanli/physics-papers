# Topological order in spin-1/2 magnets with Heisenberg exchange only

`topological-order-heisenberg.pdf` is the paper (version 2, 31 pages), `topological-order-heisenberg.tex` its source (one file; compiled with tectonic, any recent LaTeX should do).
`programs/` holds the programs behind the finite computations of Appendix B, `logs/` their output on one machine, `SHA256SUMS` the checksums of all files.

## What is proved

1. There is an explicit two-dimensional magnet of spins 1/2, with 32 spins in each unit cell, finite range, only Heisenberg couplings S_i.S_j and all of them antiferromagnetic, that has the topological order of the toric code: four ground states on the torus that no local measurement can tell apart, and an energy gap above them that does not shrink as the system grows.
2. More generally, every real Hamiltonian made of commuting projections with local topological order, the doubled Fibonacci string net included, has such a magnet; for a complex one the magnet realises it together with its complex conjugate.
3. Both follow from a general theorem: if perturbation theory generates a gapped, topologically ordered Hamiltonian at some finite order, and all lower orders are constants, then the full Hamiltonian has a gap that does not depend on the size, and the same order.
4. The same theorem gives a uniform gap for Kitaev's honeycomb model when one of its three couplings is much larger than the other two, and this gap survives small perturbations.

## Limits

- The explicit magnet has 32 spins in its unit cell; the magnets of the general theorem can need millions.
- The couplings have several widely separated sizes. How small the small ones must be, and how large the system, is not made explicit; the values that the proof gives are extremely small. These are existence results, not proposals for materials.
- Nothing is proved about the Heisenberg antiferromagnet on the kagome or triangular lattice, or about any model with a single coupling constant.
- There is no fractional spin: all anyons of these models have integer spin.
- For the honeycomb model without perturbations a uniform gap also follows from its exact solution (Remark 7.10). No priority is claimed. K. Misaki (Lean files posted on 23 December 2026, doi:10.5281/zenodo.25551293) states, according to the abstract, a uniform gap that survives small perturbations for a much larger range of couplings; we have not checked it.
- No human specialist has reviewed the proofs, and they have not been checked by a proof assistant. The programs test finite statements and small systems; that the gap is uniform in the size rests on the written proofs.
