# Hexagons and stripes in the Lengyel-Epstein model

Title of the paper: *Hexagons and stripes in the Lengyel-Epstein model: a computer-assisted proof of stability against all Bloch waves of the plane*

| file | content |
|---|---|
| `turing-patterns-plane.pdf`, `turing-patterns-plane.tex`, `figures/` | the paper (version 1), its source and its figures |
| `programs/` | two programs, tests, `verify.sh`, and `data/` with the approximate solutions |
| `logs/`, `logs-second-computer/` | output of complete runs on two computers (Apple processor with Accelerate; Intel processor with OpenBLAS), made before one line of `exist.py` was changed, see below |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## What the paper proves

The Lengyel-Epstein model describes two concentrations in the reaction of chlorine dioxide, iodine and malonic acid, a reaction in which chemical patterns are studied in the laboratory:

    u_t = Lap u + a - c u - 4 u v/(1+u^2),    v_t = sigma (d Lap v + c u - u v/(1+u^2)),    a = 16, c = 0.6, d = 1.07, sigma = 301.

- **Theorem A.** In the whole plane the model has a hexagonal pattern and a stripe pattern of large amplitude, both with wave number 1. Each is stable against all Bloch waves: disturbances of
  every wavelength and direction decay, and only slowly varying displacements of the pattern decay slowly, by diffusion. The diffusion constants are 1.251 and 0.416 (both +- 0.004) for the hexagons,
  2.018196 and 0.338291 (both +- 0.000001) for the stripes.
- **Theorem B.** Small localised disturbances of either pattern die out at least as fast as 1/t. (For the stripes and disturbances that decay like a Gaussian this also follows from Theorem A
  and a published theorem of de Rijk and Sandstede.)

## Limits

- A model with two variables in the plane, at one choice of the constants and for one wave number. At these constants the uniform state is only weakly unstable: they lie close to the lower end
  of the range of light intensities in which it is unstable, and for the wave number of the patterns it is stable. The gel of the experiment has a thickness and is fed from one side.
- The constants were chosen in 2003 to reproduce an experiment. In the dark that experiment showed disordered stripes; hexagons are not reported there. The observed pattern is not explained.
- Nothing is proved about how a pattern arises or which one is selected, or about disturbances that do not decay in space.
- That hexagons and stripes coexist in this model was known from numerical work. The proof is what we add.

## Which program certifies what

| statement | program 1 (`exist.py`, `near0.py`, `stab.py`) | program 2 (`second.py`) |
|---|---|---|
| existence, both patterns | yes | yes |
| u, v > 0 | `positive.py` | no |
| small Bloch vectors, diffusion constants | yes, wide error for the hexagons (0.072) | yes, the constants above |
| all other Bloch vectors, hexagons | 221 cells | 69 cells |
| all other Bloch vectors, stripes | 469 cells | 125 cells |

On the second computer all parts that enter the proof passed as well. One control step did not: `exist.py` refused the hexagons with wave number 1.3 (`logs-second-computer/C_hex_exist1.log`),
because of rounding in the formula for the radius r. Such an error can cause a refusal, not a false proof, because r is checked afterwards in ball arithmetic. The formula was replaced by an
equivalent one without cancellation (Section 10.1 of the paper).

The two programs share the lemmas, which are proved on paper, the files with the approximate solutions, and NumPy. Theorem B is a proof on paper from Theorem A. No proof assistant was used.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS                    # or: sha256sum -c SHA256SUMS
    pip install -r programs/requirements.txt
    sh programs/verify.sh python3 out              # all parts, about 25 minutes, up to about 1 GB
    sh programs/verify.sh python3 out "S1 S2"      # only the stripes: 10 seconds, 100 MB
    sh programs/verify.sh python3 out "H1 H2"      # only the hexagons
    python3 programs/zone.py out/data/h1.npz out/data/s1.npz out/data/zone.npz      # floating point, for the figure of the spectrum
    python3 programs/figures.py out figures        # needs matplotlib
    python3 programs/evolve.py hl 72 1 3 192       # evolution in time: hexagons plus a localised bump (sl: stripes; n: uniform state plus noise)

The last line of a good run is `ALL PROGRAMS GAVE THE EXPECTED RESULT`. In part C the stability programs must refuse two patterns that exist but are unstable; lines with `FAIL` inside those logs are the expected result.
A passed run shows that the inequalities used by the proofs hold on your computer. Last digits can differ between computers.
The paper was compiled with `tectonic turing-patterns-plane.tex`.
