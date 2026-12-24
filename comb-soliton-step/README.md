# A single pulse in the Lugiato-Lefever equation: computer-assisted proof of its stability interval

Title of the paper: *Computer-assisted proof of the stability interval of a single pulse in the Lugiato-Lefever equation at parameters of a microresonator experiment*

| file | content |
|---|---|
| `comb-soliton-step.pdf`, `comb-soliton-step.tex`, `figures/` | the paper (version 1), its source and its figures |
| `programs/` | three programs, tests, and `verify.sh` |
| `logs/` | output of these programs from our runs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## What the paper proves

The Lugiato-Lefever equation is the usual model for laser light in a small ring resonator. A pulse that circulates in the ring produces a frequency comb. For this equation,
with the published parameters of an experiment with a magnesium fluoride ring (Herr et al., Nature Photonics 2014; d = 8/225):

- **Theorem A** (pump strength f = 2.8, about 5 mW). There is one curve of single pulses. The pulse is stable against every small disturbance for all detunings zeta between a Hopf point
  in [4.7854652, 4.7856257] and a fold at 9.6716433(8). Between 4.25 and the Hopf point, and on the other branch behind the fold (followed down to 9.4966), it is unstable.
- **Theorem B** (f = 6.8, about 30 mW). For |zeta - 56| <= 0.00195 there is a stable pulse. It is 198 to 203 fs long, with 45 comb lines above half the power of line 1.

## Which program certifies what

| statement | program 1 | other programs |
|---|---|---|
| stable pulse, f = 2.8 | the whole interval | program 2: seven short intervals; program 3: 10 points |
| both ends, the single crossing, the fold, one curve | yes | no |
| unstable parts | yes | program 3: 7 points |
| Theorem B | yes | program 3: zeta = 56 only |

Program 1 uses floating point with a-priori rounding bounds, programs 2 and 3 use ball arithmetic. The lemmas are proved on paper. No proof assistant was used.

## Limits

- The picture was known from numerical work, and formulas in the experimental paper already give the upper end (9.672) and the pulse length at 30 mW (199 fs). The proof is what we add.
- At 5 mW the pulse of the equation is 453 to 612 fs long; it is not the measured pulse of 200 fs. The value zeta = 56 is our choice; the detuning of the measured pulse was not reported.
- Not treated: third-order dispersion, heating, noise, Raman scattering, several pulses, tolerances of the measured parameters, how the pulse forms.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS                 # or: sha256sum -c SHA256SUMS
    pip install -r programs/requirements.txt
    sh programs/verify.sh python3 out           # parts 1 1b 2 3 4, about 12 minutes, up to about 900 MB
    sh programs/verify.sh python3 out 1         # only program 1 for Theorem A: 5 minutes, 170 MB
    sh programs/verify.sh python3 out 2full     # program 2 on the long interval: several hours, 3 GB
    python3 programs/figure.py out figures      # needs matplotlib

The last line of a good run is `ALL PROGRAMS GAVE THE EXPECTED RESULT`. A passed run shows that the inequalities used by the proofs hold on your computer. The sweep `D` ends with the word
`INCOMPLETE` on purpose (it runs up to the Hopf point), and the control of program 2 at zeta = 4.6 must be refused. Last digits and numbers of patches can differ between computers.
The paper was compiled with `tectonic comb-soliton-step.tex`.
