# Repulsive power-law tails and the gap of the V_1 model at filling 1/3: explicit bounds and a conditional theorem

| file | content |
|---|---|
| `laughlin-power-law-tails.pdf`, `laughlin-power-law-tails.tex` | the paper (one TeX file; compiled with tectonic, any recent LaTeX should do) |
| `programs/` | five short programs, their logs, `verify_all.sh` and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The V_1 model describes electrons at filling 1/3 on a sphere with a short-range pair interaction. Its ground state is the Laughlin state, and recent preprints prove that it has an energy gap g that does not depend on the number N of electrons. The paper asks how much of a long-range repulsion lambda/r can be added before the known methods lose this gap.

## Proved from the gap of the V_1 model alone

The gap itself is taken from preprints (g = 1/25, improved to g = 1/5).

1. The part of the repulsion lambda/r with wave numbers up to K costs at most (const/g) lambda N K^5, with an explicit constant. So for every lambda >= 0 the wave numbers up to c N^(-1/5) do not close the gap for large N, where c depends on g and lambda.
2. The whole repulsion lambda/r does not close the gap if lambda N < g^2/(12 sqrt(pi)).
3. For attraction at fixed lambda < 0 the ground energy falls below its first-order value by at least a constant times |lambda| N^(3/2), up to 2N. So no method that would keep it within O(N) of that value for both signs of lambda can work for 1/r.

## Conditional

These statements assume a relative form bound and a calculus of local operators from the preprint "Uniform Stability of the Spherical Laughlin Gap" (OpenAI, 5 October 2026), which has not been refereed.

4. For every eps > 0 the neutral gap survives the repulsion lambda/r^alpha, 1 <= alpha < 2, uniformly for 0 <= lambda <= N^(-eps).
5. For every fixed lambda >= 0 it survives the smooth long-distance part lambda erf(r/l)/r of the Coulomb repulsion if N^eps <= l <= R, where R is the radius of the sphere.
6. For attraction and 1 <= alpha < 2 the gap becomes smaller than any given power of 1/N at some |lambda| of the order N^(-(1-alpha/2)).

## Limits

- **Nothing here proves a gap for electrons with the Coulomb interaction alone.** The model always contains the short-range interaction V_1 with coefficient one.
- **No fixed strength of the full 1/r repulsion is reached, not even conditionally.** For fixed lambda the distances between a fixed length and N^eps are open. Section 9 of the paper states an estimate that is missing. It would settle 1 < alpha < 2 at a small fixed coupling; for 1/r it would still leave a logarithm of N.
- Statement 5 is about the smooth function erf(r/l)/r. A sharp cut of 1/r at r = l is not covered.
- All statements concern the neutral gap on the sphere at filling 1/3. Nothing follows for the energy of single charges, for disorder or for higher Landau levels.
- The constants in the conditional statements are not explicit. The explicit bounds 1 and 2 are far from sharp and say nothing about small systems.
- The relative form bound is Proposition 8.1 of an unrefereed preprint. Its proof, including the inputs from Sections 3 to 7 and the appendix there, was read in full by an AI system, which found no gap; the finite certificate in the appendix was recomputed in exact arithmetic and, separately, from the definitions. No human specialist has confirmed this reading. The unperturbed gap on which the proof rests is formalised in Lean in the same repository; the relative bound is not. It stays an assumption here.
- No human specialist has reviewed this paper, and its own proofs have not been checked by a proof assistant.
- The programs test finite statements and small systems (N <= 9). The theorems rest on the written proofs.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS             # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3       # one to two minutes, one thread, below 0.5 GB

The last line must read `VERIFY RESULT: all parts passed and all four controls were refused`.

## Author, licence, use of AI, link

Arhan Canli, version 2, 23 December 2026. Paper, programs and logs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

Programs: https://github.com/arhancanli/physics-papers
