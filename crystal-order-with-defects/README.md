# Positional order at positive temperature in three dimensions for particles with defect groups of bounded size

Arhan Canli

| file | content |
|---|---|
| `crystal-order-with-defects.pdf`, `crystal-order-with-defects.tex` | the paper (version 3) and its source |
| `check_facts.py` | exact checks of the finite algebraic facts used in Sections 2, 3 and 5 |
| `check_facts.log` | its output |
| `toy_count_1d.py`, `toy_count_2d.py` | brute-force tests of the counting of configurations (Propositions 4.6 and 6.1) in small discrete models |
| `toy_count.log` | their output (all four runs) |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

Identical point particles in space interact through a designed isotropic pair force of finite range. IN ADDITION A RULE IS IMPOSED BY HAND: every group of
defects has diameter at most rho and carries no disclination. The rule is a constraint on many particles and not a pair force.

1. Theorem 1.1. Under this rule, at low positive temperature, there is a translation-invariant Gibbs state in which positions and axes are kept at all
   distances: for every vector z of a face-centred cubic lattice, with probability close to 1 uniformly in z, each particle near the origin has exactly one
   partner close to its position shifted by z. The state has a positive density of defects, and the defect groups may lie in any arrangement. It is a mixture
   of states with a periodic density that is not constant.
2. Theorem 1.2, on displacement fields on a given lattice in three dimensions and not on free particles: a nearly quadratic action, together with local
   perturbations that are rare but may be large where the strain is large, keeps bounded fluctuations at all distances. No rule is imposed, but the form of
   the perturbations is an assumption; for the particles of Theorem 1.1 it can be verified only with the help of the rule.

## Limits

- For the pair force of this paper without the rule, long-range order at positive temperature is open. The paper does not prove it.
- For ANOTHER force that depends only on the distance, with infinite walls at some distances, a proof in three dimensions WITHOUT any rule was posted before
  this paper, on 18 December 2026: https://github.com/SauersML/group-approximation, page
  `research/a-radial-force-gives-lattice-periodic-gibbs-states.md`. If it is right, it is stronger in kind than Theorem 1.1. We have not checked it.
- The rule excludes grain walls, long dislocation lines, long cracks, disclinations and melting by definition. One lattice labelling outside bounded islands
  is a consequence of the rule and not of low temperature.
- The rule gives much away: at one temperature and one chemical potential there are such states for every lattice constant in an interval. They need not be
  states of thermal equilibrium in the thermodynamic sense.
- The force is designed. Hard spheres, Lennard-Jones forces and real solids are not covered. No constant is computed.
- That the axes are kept with small separated defects was known in kind in two dimensions (Heydenreich, Merkl, Rolles 2014). A recent preprint (Jenssen,
  Michelen, December 2026, not checked by us) states crystallisation for hard spheres in four dimensions without any rule.

## Changes

Version 3, 31 December 2026: one reference added; no change of results. X. Sun (27 December 2026, doi 10.5281/zenodo.25692425) states a
crystalline Gibbs state in three dimensions at positive temperature, without any rule, for a pair force with a hard core. If it is right, it
is stronger in kind than Theorem 1.1. We have not checked it.

Version 2, 25 December 2026: references added and corrected; no change of results. Version 1 (24 December 2026) had missed the work of 18 December 2026
named above and said that the combination of its properties had not been found elsewhere; the abstract, the introduction and the sentences on what is open
are corrected. Also added: W. Nilsson, 11 December 2026, on ground states (https://github.com/OpenRSI-Foundation/physics-commons/issues/510).

## How to verify

The proofs are in the text and have to be read; Sections 4 and 5 deserve the most attention. The programs check only small finite facts and small
models. In the models every configuration is listed; with the definitions of the paper (NEW) each one is counted exactly once and both partition functions agree
as fractions, with two earlier versions (OLD1, OLD2) this fails in some of them:

    shasum -a 256 -c SHA256SUMS        # or: sha256sum -c SHA256SUMS
    python3 check_facts.py             # Python 3.8 or newer, no packages, about one second; last line: RESULT all checks passed
    python3 toy_count_1d.py small      # also: large; seconds, about 60 MB; the lines NEW must end with PASS
    python3 toy_count_2d.py small      # also: large; some minutes, about 60 MB; the lines NEW must end with PASS

The paper compiles with `tectonic crystal-order-with-defects.tex` or any recent LaTeX.

## Use of AI tools

The proofs, the programs and the text were made by AI systems. No human specialist has checked them.
