# An upper bound for the smallest gap of a superconductor from the exponent of its penetration depth

Paper: `smallest-gap-from-penetration-depth.pdf` (source `smallest-gap-from-penetration-depth.tex`), 1 January 2027.

**The rule.** Read the local exponent n = d ln(Delta lambda)/d ln T of the magnetic penetration depth at a temperature T. Then the smallest gap is at most X(n) kT, and X(n) < n + 0.69.

| n | 1 | 1.5 | 2 | 2.5 | 3 | 4 | 6 |
|---|---|---|---|---|---|---|---|
| X(n) | 1.69 | 2.17 | 2.63 | 3.09 | 3.55 | 4.50 | 6.47 |

No lambda(0), no calibration, no Fermi surface and no gap model is needed.

**Proved for** independent quasiparticles with a local response: clean crystals with any bands and any gap shape, and a uniform gap with nonmagnetic scatterers of any strength, as long as this gap is constant over the temperatures used. Other kinds of dirt: numerical tests only.

**What it does not say.** It gives ceilings only: it proves neither a node nor a full gap. Regions with a low transition temperature, a gap that falls like a power of T in a dirty crystal, a sample warmer than the thermometer, phase fluctuations and surface states can make an exponent falsely low; the paper says from which size on.

**Use.** Published curves of NbSe2, MgB2, KFe2As2, nickelate films and UTe2, read from the figures. No published gap that we compared is contradicted (in units of Tc). For UTe2 the paper gives the temperature and the precision that would test a full gap of about 0.19 Tc.

**Status.** The proofs, the programs, the readings of the figures and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## Programs (they test the formulas, they do not replace the proofs)

Python 3 with numpy and scipy (the figure reader also needs Pillow).

    sh verify.sh python3      # runs the four programs again and compares with logs/ (about a minute, up to 100 MB)

- `programs/bounds.py`: the functions X and Z, 4000 random sets of bands with Landau matrices, eleven dirty cases, spread of Tc, two controls that must fail.
- `programs/dirty.py`: the mixture formula against the Matsubara sum, sizes of phase fluctuations and of a spread of Tc.
- `programs/ceilings.py points points`: ceilings from the points, controls with made-up curves, design of the UTe2 measurement.
- `programs/second.py points`: a second program, written from the statements only: random sets of bands, a direct solution of the quasiclassical equations with dirt, falling gaps with dirt (one control outside the hypotheses), a second reading of two UTe2 curves, spread of Tc, warm sample.
- `programs/read_figures.py`: how the points were read (needs the two figure pages, not included). Sources: `points/SOURCES.txt`.
