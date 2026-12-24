# A positive lower critical field for hard-core lattice bosons at every density, from two copies in different magnetic fields

| file | content |
|---|---|
| `critical-field-every-density.pdf`, `critical-field-every-density.tex` | the paper (version 2, 24 December 2026) and its source |
| `programs/` | two separately written sets of tests with controls, reference logs, and a README of its own |
| `lean/` | a Lean 4 proof of Lemma 3.1 and Theorem 2.1, with a README of its own; begin with `TwoCopiesStatement.lean`. Theorems 2.3 and 2.4 (the critical field) are not in it |
| `LICENSE` | CC BY 4.0; the folder `lean/` is under the Apache License 2.0, see `lean/LICENSE` |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: hard-core bosons with nearest-neighbour hopping 1 on the periodic cubic lattice of side L, chemical potential mu, temperature zero.
A gauge field A sits on the bonds. a_0/V is the density of the condensate in the ground state without a field, and m = (1/2) (a_0/V)^(1/2).

1. Theorem 2.1, explicit, for every L >= 3, |mu| <= 6 (with at least one particle in the ground state), every gauge field A and every state w,
   with v_x = w(S^-_x):

       w(H_mu(A)) - E_mu(0) + (12 + |mu|)/(2 a_0)  >=  (m^2/2) sum over bonds |v_x - exp(i A_xy) v_y|^2 .

   The error is at most 9/a_0 (version 1 had 27/a_0).

2. Lemma 3.1, the tool behind it: two copies of hard-core bosons on any finite graph without loops, with any site potentials (the same in both copies), whose
   bonds carry arbitrary 2x2 matrices of norm at most 1 that mix the copies, never have an energy below twice the ground state energy of one copy
   without a field. No reflections, no half filling. Also for the traces of exp(-beta K).
3. Theorem 2.3: let the magnetic field B be static and classical, with the energy (1/2g^2) sum (B_p - H_p)^2. At every density strictly between
   empty and full there is a threshold H_0 = c min(g^2, 1) > 0 that does not depend on L: for |H| < H_0 and all large L the state of lowest total
   energy has B = 0 on every plaquette. Theorem 2.4 is the bound for all fields behind it.

## Limits

- H_0 and the size L_0 have no numbers (the proof uses compactness). Theorem 2.1 is explicit.
- Theorems 2.3 and 2.4 use two theorems on order WITHOUT a field from the papers in the folders `condensation-every-density` and
  `twist-every-density`, and an elementary inequality from `hard-core-critical-field`. The second of these theorems is proved on paper with one
  inequality certified by programs; a weaker form of the other one has been checked in Lean 4.
- Lemma 3.1 and Theorem 2.1 have a complete proof in Lean 4 (folder `lean/`). The Lean proof of Lemma 3.1 is different from the one in the paper. The order of the
  ground state without a field, a_0 > 0, is an assumption there. Corollary 2.2, Theorems 2.3 and 2.4 and Sections 5 to 10 have not been
  checked by a proof assistant.
- Temperature zero, three dimensions, a torus without surface, a static classical field. No force between different sites: with a
  neighbour attraction, a strong or a weak neighbour repulsion there are graphs on which Lemma 3.1 is false (Section 3.2).
- No electrons, no real material. H_0 is a lower bound for the critical field of the model and not its value.
- The search for earlier work was limited. No human specialist has reviewed the proofs.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # about 5 minutes, at most 290 MB: runs everything again; last line: ALL VERIFIED

The Lean proof is compiled and checked as described in `lean/README.md`.

The proofs of this paper use no computer; the programs are tests in floating point. The paper was compiled with tectonic
(`tectonic critical-field-every-density.tex`).

## Changes

Version 2 (24 December 2026): Lemma 3.1 and Theorem 2.1 in Lean 4 (`lean/`); the error in Theorem 2.1 is (12 + |mu|)/(2 a_0), at most 9/a_0, in the
place of 27/a_0, and 900 stands in the place of 2700 in Corollary 2.2; a new test (`programs/one_reference.py`), and the sharper bound in `programs/two_comparison.py`. Theorems 2.3 and 2.4 are unchanged.
