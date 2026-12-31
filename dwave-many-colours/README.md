# Uniform d-wave superconductivity in a t-J model with many colours and a term that suppresses uneven doping

Paper: `dwave-many-colours.pdf` (source `dwave-many-colours.tex`), 31 December 2026.

**The question.** Electrons in the copper oxides repel each other strongly and still form pairs with d-wave symmetry. The t-J model (hopping t, no double occupancy, exchange J) is a standard model for this. Which state wins in it is open. Here the question is answered in a limit: the electrons get N colours, the member N = 1 is exactly the t-J model, and N goes to infinity.

**The result**, for a term W (n - mean)^2 on every site with W > 8 t^2/J:
- For J/t = 0.3 and doping 0.174 to 0.346, and for J/t = 0.4 and doping 0.25 to 0.333, there is one transition temperature. Below it uniform d-wave superconductivity is the only equilibrium state, above it the normal state. Dimers, stripes, waves of the pair density, s-wave pairs and all mixtures have a higher free energy.
- The transition temperature falls with the doping. The superfluid stiffness is positive and at most 2 t times the doping. So there are two energy scales. The energy gap has four nodes.
- The term with W is needed: at temperature 0.01 t and W = 0 a state divided into undoped dimers and a doped part has a lower free energy than the uniform state (J/t = 0.3: doping 0.174 to 0.30; J/t = 0.4: 0.25 to 0.333). This rests on two programs in double precision with a margin, not on interval arithmetic.

**What it does not say.**
- N goes to infinity at a fixed size and temperature, then the size grows. For finite N, so for the t-J model itself and for the copper oxides, the question stays open.
- The exchange is kept in the form of singlet pairs. Bond order and flux then have no exchange energy, and they are excluded only within this choice.
- For N = 1 the term with W is only a shift of the chemical potential. In the limit it is a real assumption, and a strong one: 26.7 t for J/t = 0.3, while W = 1.25 t is known to be too small at doping 0.19. Its physical meaning is that of the Coulomb repulsion, which keeps the density even.
- Antiferromagnetic order has no energy of order N, so it cannot compete. One colour may occupy a site twice. Phase fluctuations are absent; even one bond condenses. So nothing follows about the true transition temperature, and there is no dome.

**What is new and what is not.** The physical picture is due to Anderson (1987), Baskaran, Zou and Anderson (1987), Kotliar and Liu (1988), Affleck and Marston (1988), Read and Sachdev (1991), Vojta and Sachdev (1999), and Vojta, Zhang and Sachdev (2000), who computed the phases of this kind of limit numerically: they found uniform d-wave pairing at larger doping, up to 0.25, with a 1/r repulsion, and the separation of the holes without a long-range repulsion. New, as far as we found, is the proof that no other state has the same or a lower free energy, at all temperatures in an explicit region, and the proof, in double precision, that the term with W cannot be dropped. The places where we searched are in Section 1.6. HAL was not searched.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. The main inequality is certified by interval arithmetic; the single transition temperature and the need for W rest on double precision with a margin far above the rounding error. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

Some minutes, one thread, below 280 MB; needed: numpy, scipy and a C++ compiler. The last line must be `RESULT ALL PASSED`. With `FULL=1` in front, the certificates are repeated completely (about half an hour more).

| file in `programs` | content |
|---|---|
| `second/boxes.cpp` | condition (C) by interval arithmetic for the full intervals; method and error bounds in `second/METHOD.md` |
| `second/check.py` | reads the stored trees of boxes, checks in exact arithmetic that nothing is left out, decides every verdict again |
| `cert.cpp` | condition (C) by another method in double precision, doping 0.19 to 0.32 and 0.28 to 0.32 |
| `onetc.cpp` | one transition temperature for each doping, falling with the doping (double precision) |
| `separation.py`, `separation2.py` | the term with W is needed (Theorem 4): two programs with different bounds and quadrature (double precision); each tests the hypothesis of Lemma 7.1 in every cell |
| `limit.py` | the limit theorem on one bond: exact free energies up to 48 colours (floating point) |
| `checks.py` | single steps of the proofs; the numbers of Table 3 and Figures 2 and 3 (floating point) |
| `verify.sh` | runs everything, with controls that must be refused |
| `logs` | outputs of the runs of 31 December 2026; `trees.tar.gz` holds all boxes |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
