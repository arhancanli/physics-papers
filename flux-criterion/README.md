# A criterion for no magnetic flux below an explicit applied field: two inequalities for the energy of lattice matter

**This is a criterion, not a theorem about all matter.** Two inequalities for the energy of the matter are the hypotheses; they have to be proved for each kind of matter. In Lean they are proved for
hard-core bosons at half filling (even L >= 10^10) only. The conclusion is about the state of lowest total energy on a torus with a classical static field. The threshold is a lower bound for the field at which
flux enters, not the critical field. No surface, no currents, no real material. Details: "Limits" below.

| file | content |
|---|---|
| `flux-criterion.pdf`, `flux-criterion.tex` | the paper (version 1) and its source |
| `lean/` | a Lean 4 proof of Theorem 2.2 (the criterion) and of its hypotheses for hard-core bosons at half filling, with a README of its own; begin with `NoFluxStatement.lean` |
| `programs/` | programs for the table and the examples, a second set of tests, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 for the text; the Lean files and the programs are under the Apache License 2.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Matter on a periodic cubic lattice of side L is coupled to a static classical magnetic field B with an energy of its own. E(A) is the energy of the matter as a function of
the gauge field A; it may be any function. M(A) is the smallest gradient energy that unit vectors with many complex components can have in the field A. Suppose that for all A

    (D)  E(A) >= E(0)                          no field lowers the energy of the matter
    (L)  E(A) - E(0) >= a M(A) - C             with a > 0 and C independent of the size

1. (Lean) In an applied field |h| < H_1, 1/H_1 = 1/pi + pi/(g^2 a), the state of lowest total energy has no flux through any plaquette, for all L > C g^2/(2 pi (H_1 - |h|)).
   Each flux quantum costs at least (2 pi/g^2)(H_1 - |h|) per unit of length, up to the constant C in total. Above pi q every state of lowest energy has a field
   (q = 1 for particles that see A, q = 2 for electrons when A is the phase of a pair).
2. (paper) A larger threshold H_2(g^2 a) from the same two inequalities. For g^2 a to 0 and to infinity it is the best one that they allow. For small g^2 a it is pi times H_1.
3. (paper) The same with a weaker inequality, E(A) - E(0) >= a M(A) - c sum B^2 - o(L), which is known for more kinds of matter; and what remains true without (D).
4. Examples: a weakly diamagnetic body has (D) and not (L), and flux enters at a field that goes to zero with growing size; a small paramagnetic ring inside a superconductor
   leaves (L) true and (D) false, and creates a field at one place; free electrons at half filling have neither property, and for strong coupling they create a field.

## Limits

- The two inequalities are hypotheses. "For any matter" would be wrong: they have to be proved for each kind of matter, and for normal metals (L) is expected to be false.
- Proved in Lean, in the subfolder `lean`, for hard-core bosons at half filling (a = 1/3000, C = 4, even L >= 10^10). Proved on paper, in earlier papers, for quantum rotors and for electrons in some
  designed lattices. For lattice bosons at other densities and for other designed lattices of electrons, among them the one with repulsion only, just the weaker inequality of item 3 is proved. For most of
  these a constant is not computed. For electrons it is proved in Lean for one designed lattice
  with an attraction, in the folder `no-flux-electrons` (version 4, Section 15.3), not here; the size of the hopping is not computed there.
- H_1 and H_2 are lower bounds for the field at which flux enters. They are not the critical field of any model.
- A classical static field, the state of lowest total energy (or a free energy), a torus without a surface. No currents, no penetration depth, no real material.
- The search for earlier work was limited. No human specialist has reviewed the proofs.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # about a minute: runs everything again; last line: ALL VERIFIED

For the Lean files see `lean/README.md`. The paper was compiled with tectonic (`tectonic flux-criterion.tex`).
