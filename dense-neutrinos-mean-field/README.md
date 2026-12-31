# Mean-field flavour evolution of dense neutrinos from the full neutral-current contact interaction: error bounds for large volumes and G_F P^2 -> 0, uniform in the number of neutrinos

Paper: `dense-neutrinos-mean-field.pdf` (source `dense-neutrinos-mean-field.tex`), 31 December 2026.

**The question.** In a supernova neutrinos are so dense that they change each other's flavour. This is usually computed with mean-field equations, in which every neutrino feels only the average of the others and keeps its momentum. The interaction also contains terms that change momenta, and exact computations with a few neutrinos show momenta that change as fast as flavours. Is the mean field right?

**The setting.** The complete neutral-current contact interaction of neutrinos and antineutrinos with each other, with every term that changes momenta and with a momentum cut-off, in a box of side L. P is the typical momentum, eps = G_F P^2 (1.2e-9 at 10 MeV), mu = G_F P^3, eta = max(eps^(1/2), 1/(PL)). The start is a state without correlations.

**The results.**
- The distance per mode between the true one-particle density matrix and the solution of the mean-field flavour equations is at most C eta^(1/2) e^(C mu t) for homogeneous starts. C depends on the cut-off, but not on the number of neutrinos.
- For plane-wave starts in large boxes the net change of the occupation of the momenta is at most C eps e^(C mu t) per mode. So at fixed density and cut-off, for PL -> infinity and eps -> 0, the momenta do not equilibrate at the rate G_F n.
- In a small box this can fail. For two neutrinos of different flavour with opposite momenta along an edge of a cube with PL = 2 pi the fraction that leaves its momenta follows (4/9) sin^2(3 sqrt2 G_F n t) up to O(eps), however small eps is; in a fixed box in which this edge is longer than the others it is O(eps^2). The motion comes from exact coincidences of kinetic energies. Computations with a few modes do not decide what happens in a large volume.

**What it does not say.**
- It is a statement about the limit eps -> 0. The constant C is not sharp. For a real supernova the proved range is far less than one flavour time, at most about 0.003 of one at the neutrinosphere.
- The comparison with the flavour equations is for homogeneous starts. Only the left-handed field is present: flips of the helicity are not covered. There is a cut-off. Collisions, which act at times 1/(eps mu), are not reached.

**What is new and what is not.** The closest work in physics is Froustey, Rrapaj, Liu, Li, Iancu and Cirigliano (arXiv 2606.12404, 10 June 2026), who compare kinetic equations and many-body evolution for a few neutrinos in a box and name the domains of applicability as the key question. Equilibration of momenta at the rate G_F n is discussed by Carlson, Roggero and Neill (arXiv 2603.12192) and by Cirigliano, Neill, Ralph and Yamauchi (arXiv 2612.31300). Errors that depend only on the density and not on the number of particles are not new: Fresta, Porta and Schlein proved them for extended Fermi gases in another regime. The method is that of Benedikter, Porta, Schlein and coauthors. New, as far as we know, are the error bound for the complete neutral-current contact interaction, the small parameter that comes only from the kinetic phases, and the pair of statements on large and small boxes. Details and the places where we searched are in Section 1.4. HAL was not searched.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are on paper only)

    bash programs/verify.sh python3 OUTFOLDER

A few minutes, one thread, below 280 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. All results are floating point.

| file in `programs` | content |
|---|---|
| `fewmode.py` | exact dynamics of two and four neutrinos in small boxes, in two ways, against the law of Theorem 4; the complete field with antineutrinos (23328 states); four controls that must fail |
| `pairs.py` | second-order moved fraction in larger boxes, in two ways, and the golden rule in infinite volume; two controls that must fail |
| `identity.py` | the identities of Sections 2, 3 and 5 on a model with three modes; one control that must fail |
| `rates.py` | the numbers of Section 8 (rate, supernova table) |
| `verify.sh` | runs everything and checks the controls |
| `logs` | outputs of a complete run (31 December 2026), the source of all numbers and figures in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
