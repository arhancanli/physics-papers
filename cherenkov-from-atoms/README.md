# Cherenkov radiation from the atoms of a crystal: threshold, cone and Frank-Tamm energy with an explicit error bound

Paper: `cherenkov-from-atoms.pdf` (source `cherenkov-from-atoms.tex`), 26 December 2026.

**Result.** A charge moves with constant velocity v along an axis of a perfect cubic crystal. The atoms are polarisable balls in empty space; between them acts the full electromagnetic field with the speed c. No refractive index is put in. For each frequency at which the atoms are transparent and the index n (Lorentz-Lorenz, computed from the atoms) is below 3.3, and for which the wavelength is long enough against the distance of the atoms (exact conditions in Section 2.4 of the paper; visible light fulfils them):
- Below a sharp speed, c divided by the exact index of the crystal along the axis, the charge loses exactly no energy at this frequency, on every path parallel to the axis. This holds down to the speed omega a/(2 pi - n omega a/c), for visible light less than 0.001 c. The same holds, in a smaller window of speeds, along every crystal direction whose period is shorter than half a wavelength in the crystal.
- Above that speed it loses the energy given by the formula of Frank and Tamm, no matter how close to the atoms the path runs, with an explicit absolute error of the order (a/wavelength)^2. Example: n = 1.5, a = 0.3 nm, v = 0.9 c, balls of radius 0.4 a: 221.71 photons per cm between 400 and 700 nm, error below 0.07.
- After a path of finite length L the energy lost in a band of frequencies that lies on one side of the threshold is L times this value plus a term that stays bounded.
- In directions that are not crystal directions the loss below the threshold is in general not zero. Averaged over all directions it is of order (omega a/c)^3; for visible light, n = 1.5 and v = 0.6 c at most a few times 10^(-8).
- For atoms with one absorption line the total loss at all frequencies without the X-rays is, for long wavelengths, the known formula of Fermi (1940) with the local-field shift of the theory of the density effect; here the crystal is the starting point and no cut-off has to be put in.

**Limits.**
- A perfect crystal. Water and all disordered matter are not covered; there the loss below the threshold is not exactly zero.
- A classical charge that moves uniformly: no recoil, no deflection, no ionisation. In real matter ionisation takes thousands of times more energy than the visible Cherenkov light.
- Each frequency by itself, with n < 3.3. The total loss over all frequencies is not zero. From n = 3.43 on, still below the absorption line, short collective waves of the atoms take energy at speeds far below c/n.
- Exact darkness only along crystal directions of short period, and not for speeds below the lower end given above; there light appears again.
- The error is absolute, not relative.
- Some constants were computed in double precision with explicit bounds for truncation and grid steps, without enclosing rounding errors.

**Earlier work.** The formula is due to I. Frank and I. Tamm (1937); E. Fermi (1940) derived it from oscillators through the permittivity. Microscopic treatments: A. Bohr (1948, averaged fields), U. Fano (1956), D. A. Tidman (1956), H. T. Yura (1962), F. Henin (1963), R. Pratap (1967); the last five we know only by abstract (Fano, Tidman, Yura) or by title (Henin, Pratap). Periodic media: Luo et al. (2003) showed emission at every speed; Garcia de Abajo and Blanco (2003) computed the loss of an electron along a crystal of small balls and compared it with an effective medium; Kremers, Chigrin and Kroha (2009) gave an exact formula for a given periodic permittivity and noted the minimal speed c/n_eff of the waves without umklapp at low frequency and, above it, the approach to a homogeneous medium. A machine-checked proof of the formula for a homogeneous medium of given index is in the repository sherrylixuecheng/atlas-coelestis (23 December 2026). New, as far as we found: a derivation from discrete atoms that bounds the error, and a mathematical proof that the loss of a crystal vanishes exactly in a window of speeds.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about ten minutes, one thread, less than 100 MB)

The last line must be `RESULT ALL PASSED`. Two controls must fail inside the script: the formula of Frank and Tamm with an additional local-field factor ((n^2+2)/3)^2, once in `a3_bound_check.py` and once in `check.py`. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS) and stop above 100 MB; see `guard.py`.

| file | content |
|---|---|
| `programs/crystal.py`, `bound.py` | lattice sums of the crystal; the error bound of Theorem D |
| `programs/a1_static.py`, `a2_constants.py` | the constants used in the proof (Lemmas 4.1 to 5.2) |
| `programs/a3_bound_check.py`, `a4_inequalities.py` | Theorem D on random cases, with a control; every inequality of Sections 4 to 6 at random points |
| `programs/a5_scaling.py`, `a6_threshold.py` | size of the error for several frequencies; loss just below and just above the threshold |
| `programs/a7_finite_path.py`, `a8_directions.py`, `a9_total_loss.py`, `a10_numbers.py` | tests of Theorems E, F, G; numbers of Section 10 |
| `programs/b1_real_space.py` | separate program: finite bundle of atomic chains, fields in real space, force of the atoms on the charge |
| `programs/b2_contour.py` | separate program: other lattice sums, loss by integration in the complex plane; also a case with n = 4.3 where the loss does not vanish |
| `programs/ewald.py`, `b3_...` to `b7_...` | separate program: point dipoles with Ewald sums, loss without any search for poles; table 2, axis index, directions, photons, dark cases |
| `programs/figure.py` | data and drawing of the two figures |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

All numbers are ordinary floating point numbers. Apart from the constants of `a1_static.py` and `a2_constants.py` they are tests; the proofs do not use them.

## Where we searched for earlier work (25 and 26 December 2026)

| place | words |
|---|---|
| Web (more than 30 searches) | microscopic derivation, dipole lattice, local field, periodic and nanowire media, homogenisation with a moving source, rigorous proofs, tracer particle in a Bose gas, density effect, the authors named above, publications of 2026 |
| Crossref, all years and since September 2026 | microscopic theory of Cerenkov radiation; Cerenkov effect in crystals; lattice of dipoles; local field; umklapp; finite path length; density effect and lattice; Fermi and Lorentz-Lorenz; energy loss theorem (more than 30 word choices) |
| Semantic Scholar | works that cite Kremers et al., Tidman, Henin, De Roeck et al. |
| DataCite (Zenodo and others), since 20 October 2026 | Cherenkov with crystal, atoms; energy loss with lattice and dipoles; refractive with atoms and theorem |
| GitHub: repositories, code, issues, pull requests | Cherenkov with theorem, proof, atoms, lattice, dipoles, threshold, Lean; Frank-Tamm; Lorentz-Lorenz; critical velocity |
| Public problem lists and preprint indexes | physics-commons, open-math-agents, open_quantum_problems, preprints of openai/math, airr.science (3666 entries on 26 December); arXiv listings of 21 to 25 December 2026 (optics, mathematical physics, classical physics, accelerator physics) |

Not done: OpenAlex (closed to us on these days by its request limit). The full texts of Fano, Tidman, Henin, Pratap and Yura were not read.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
