# Titov's conductance peak in neutral graphene with a gate line of finite width: numbers for an experiment

Paper: `graphene-gate-line.pdf` (source `graphene-gate-line.tex`), 1 January 2027.

**The question.** A short, wide, clean strip of graphene conducts least when it is neutral. Titov showed in 2007 that a line of potential without width, drawn across the strip, turns this minimum into a maximum. That effect, and its curve against the energy, are Titov's. What is left of it for a line that a real gate makes, at a few kelvin, between contacts that dope the strip, in graphene that is not perfectly clean?

**The result** (calculated, floating point). Strip of 200 nm, line gate 20 nm wide, back gate at an effective distance of 20 nm, 1 micrometre wide, 4 K: without line voltage a dip of 7.3 e^2/h; with 80 mV on the line a peak of 24 e^2/h at nearly the same back gate voltage, with 11 and 12 on the two sides. The screening of the line by the graphene is included. A second way through the whole calculation gives 7.7, 22.5, 10.7 and 12.8.

**The limits.** Charge puddles of about 4 meV rms or less: at 4 meV 71 of 72 computed strips (three runs of 24) show the peak and none of 48 shows one without line voltage; at 7 meV only 46 of 72 show it. The line must repel the carriers that the contacts bring. At 10 K collisions between electrons, which are left out, may matter (an estimate).

**What it does not say.** No experiment. No exchange, no real contact metals, no air above the line gate.

**Status.** The calculations and the text were made by AI systems; no human specialist has checked them.

## How to run the programs

    bash programs/verify.sh python3 OUTFOLDER

About 25 minutes, one thread, below 280 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. This tests the calculation inside the model, not the model.

| file | content |
|---|---|
| `programs/strip.py` | square line in an ideal strip: closed formula against matrix products, temperature, doping, length; two controls that must fail |
| `programs/device.py` | real gates and contacts as conductors, density and potential computed together, conductance against back gate and line voltage; two controls that must fail |
| `programs/puddles.py` | single strips with random potentials; two controls that must fail |
| `programs/checks.py` | other methods: honeycomb lattice, the device by a second route, zigzag side edges, tilted line; three controls that must fail |
| `programs/logs` | outputs, the source of the figure and the tables |
| `figures/make.py` | writes the curves and tables from the logs |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
