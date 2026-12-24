# Residual entropy of generic lattice systems

| file | content |
|---|---|
| `residual-entropy.pdf`, `residual-entropy.tex` | the paper (version 1) and its source |
| `programs/` | programs for the 123-state model, two tests, a control that must fail, one script that runs everything |
| `logs/` | output of these programs from our run (memory figures and one node count differ a little from run to run) |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The residual entropy is the limit of the entropy density at temperature zero. By Aizenman and Lieb (1981) it is the largest entropy density
of a translation-invariant ground state. All interactions are translation invariant and may contain many-body terms.

1. Criterion: if a dense set of interactions has one ground state of small entropy each, then the residual entropy is zero for a generic interaction.
2. Classical systems, every dimension: the residual entropy is zero for a generic interaction in every weighted space, and for almost every
   interaction with exponential decay (prevalence: add a small random interaction, the result is zero with probability one).
3. Classical systems with strictly nearest-neighbour terms on the square lattice: a model with 123 states per site has residual entropy
   (log 2)/195, and the value does not change for all small changes of the one-site and nearest-neighbour terms.
4. Quantum systems, partial: zero for a generic interaction in spaces that allow slowly decaying many-body terms; arbitrarily small after
   small finite-range perturbations of commuting interactions.

## Limits

- Quantum interactions of finite range or with exponential decay: OPEN. The paper names the statement that is missing.
- The perturbations are many-body terms, not pair terms alone. For absolutely summable classical pair interactions the generic statement
  has been known since Miekisz (1988) and Radin (1989). It does not reach exponential decay.
- Nothing is proved at a fixed particle density, and there is no rate in the temperature.
- The stable positive value holds only for strictly nearest-neighbour terms in two dimensions. A small term between diagonal neighbours
  removes it. Longer loops for larger windows were found in tests, without a proof.
- The search for earlier work was limited. No human specialist has reviewed the proofs.

## How to verify

    shasum -a 256 -c SHA256SUMS      # or: sha256sum -c SHA256SUMS
    cd programs
    sh verify_all.sh python3 out     # about a minute, below 300 MB; last line: ALL VERIFIED

Only the standard library of Python 3.8 or newer is needed. The script also runs the checks on `control_picture.txt`, a wrong model that both
checking programs must reject. The paper was compiled with tectonic (`tectonic residual-entropy.tex`).
