# The light of an excited atom in a magnetic field: Zeeman lines and the Hanle effect from the quantised field, in the limit of small coupling

Paper: `zeeman-and-hanle-light.pdf` (source `zeeman-and-hanle-light.tex`), 30 December 2026.

A magnetic field first turns the polarisation of the light of an atom (Hanle 1924) and then, when it is stronger, splits its colour (Zeeman 1896). The paper derives both from the Hamiltonian of electrons and quantised light, for weak coupling.

**This is a limit theorem.** The fine-structure constant alpha tends to zero, the constants in the error bounds are not computed, and at alpha = 1/137, that is, for every laboratory field, nothing is proved.

**The formulas are old.** They date from 1896 to 1933. For model atoms with finitely many levels the limit without error bound follows from known theorems (Davies 1978, Derezinski and De Roeck 2008), and the decay law of excited levels without magnetic field was known with error bounds (Hasler, Herbst and Huber 2008; Abou Salem, Faupin, Froehlich and Sigal 2009). New, as far as our search up to 26 and 30 December 2026 shows, is the derivation from the atom itself, for the emitted light, with an error bound that is uniform in the magnetic field as long as B is far below alpha.

**Model.** N electrons with spin and Coulomb forces, a fixed nucleus without spin, the quantised field with a cutoff at atomic energies and no infrared cutoff, a constant magnetic field, and a spin-orbit term of its true size alpha^2 that is added by hand. The first excited level must be reached by electric dipole light: hydrogen 1s, 2p; for alkali atoms this is an assumption that agrees with the observed levels.

**Results.** B is the magnetic energy in units of four Rydberg energies, the natural width Gamma is of order alpha^3.
1. The state of atom and light is explicit up to C (alpha + (B/alpha)^3)(1 + alpha^3 t) in norm: excited atom without photon, or ground level with one photon of known wave function.
2. The law of frequency, direction and polarisation of the photon is known in total variation, on the scale of the natural width.
3. Far above the width: separate lines with Lande's factors, their weights and polarisations; above the fine structure the normal triplet.
4. Fields comparable with the width: along the field the plane of polarisation is turned by (1/2) arctan x and the contrast is reduced by (1+x^2)^(-1/2), x = 2 g_J mu_B B/(hbar Gamma). Proved for the light in a small cone, also resolved in time.
5. The same with the excited state prepared by a weak polarised laser pulse.

**Not covered.** alpha = 1/137; the anomalous magnetic moment of the electron, which shifts real lines by amounts comparable with the natural width; nuclear spin, which real hydrogen and sodium have (hyperfine structure changes real Hanle curves); the mercury line 253.7 nm of Hanle's experiment, the cadmium line, and other levels with several channels of decay; moving atoms; strong or steady light. Section 1.6 of the paper gives the list.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant. A note on what was read of each source is in Section 1.7 of the paper.

Companion papers: [antibunching-from-the-quantised-field](https://github.com/arhancanli/physics-papers/tree/main/antibunching-from-the-quantised-field) (an atom driven by a laser), [rayleigh-fourth-power](https://github.com/arhancanli/physics-papers/tree/main/rayleigh-fourth-power) (scattered light).

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about three minutes, up to 150 MB)

The last line must be `RESULT ALL PASSED`. Three controls must fail inside the script: the Hanle formula with x/2 in place of x, outputs in which the levels J = 3/2 and J = 1/2 are exchanged, and the atom without the level shifts of order alpha^3. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/a1_formulas.py` | matrices of 2p to 1s with spin: numbers, helicity, D lines, levels in any field, Hanle effect, mean over a cone |
| `programs/a2_atom.py` | planar atom with a companion level, at most two photons, magnetic field: Schroedinger equation against the finite-level atom |
| `programs/a3_pulse.py` | atom driven by a weak pulse: the same comparison |
| `programs/figure.py` | draws `figure.pdf` (illustration of the formulas) |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

All numbers are ordinary floating point numbers. They are tests; the proofs do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
