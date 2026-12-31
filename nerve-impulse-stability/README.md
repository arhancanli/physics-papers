# A travelling pulse of the Hodgkin-Huxley equations at 18.5 degrees: existence, spectrum and nonlinear stability by a computer-assisted proof

Paper: `nerve-impulse-stability.pdf` (source `nerve-impulse-stability.tex`), 1 January 2027.

**The question.** A nerve impulse keeps its shape and speed over a metre of nerve. Hodgkin and Huxley wrote down the equations in 1952 and computed the speed. If the impulse is disturbed a little, does it come back? Computations say yes. Here is a proof for the equations of 1952 at one temperature.

**The result**, for the printed constants at 18.5 degrees Celsius:
- *The fast pulse.* There is a travelling pulse with K = 10.43805106... per ms, that is 18.73188825... m/s for the fibre of 1952. In the half plane Re lambda >= -0.4 per ms the linearised equation has only the simple eigenvalue 0, which belongs to a shift of the pulse. Every solution that starts close enough to the pulse (norm of H1, all four components) approaches a shifted copy of it at least like exp(-0.4 t), t in ms.
- *The slow pulse* (one program). There is a second pulse, 5.6243 m/s and 17.5 mV high. Assuming the accuracy of the floating-point library (hypothesis (H), Section 7.2 of the paper), it has exactly one growing mode and is unstable.

In the classical picture the fast pulse is what a nerve carries and the slow one stands at the threshold between dying out and firing. The part about the threshold is not proved here.

**What it does not say.** One temperature, one set of constants, an infinitely long uniform fibre, small disturbances. The allowed size of the disturbance is not computed. It is not proved that these are the only pulses. Large stimuli are not treated.

**What is new and what is not.** The existence of the fast pulse is not new: C. Hendrick proved it with computer assistance (doi 10.5281/zenodo.23013934, 28 September to 2 October 2026), also at 6.3 degrees; that paper does not claim stability or the slow pulse. Existence for equations changed by a small parameter: Hastings 1976, Carpenter 1977. Theory of stability for nerve equations: Evans 1972 to 1975, Evans and Feroe 1977. Singular limits: Ikeda, Mimura, Tsujikawa 1989. FitzHugh-Nagumo equation: Arioli and Koch 2015. New, as far as we found, are the spectrum and the stability of the fast pulse and the existence and instability of the slow pulse for the equations of 1952. Section 1.4 says which of these papers we read, and where we searched.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. The existence of the fast pulse was certified by two programs with different methods (ball arithmetic; the large matrix products of program B in double precision with bounds for the rounding errors). Its spectrum was certified by program A in ball arithmetic and confirmed by program B in double precision, with rounding bounds derived from hypothesis (H). The slow pulse rests on program B alone: its existence is certified as above, its spectrum and instability hold under (H). The step from the spectrum to the full equations is on paper. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

Ten to twenty minutes, one thread, below 280 MB; needed: numpy, scipy, mpmath, python-flint. The last line must be `RESULT ALL PASSED`. With `FULL=1` in front, the existence proof and the matrices along the pulse are made again too (less than an hour more); `FULL=only` runs this long part alone. Both parts were run with the files of this folder on 1 January 2027 and passed.

| file in `programs` | content |
|---|---|
| `hhflow.py`, `hhcert.py` | program A: Taylor series of the equations; steps with error bounds, block at rest, transfer matrices |
| `pulse.py` | program A: existence of the fast pulse; controls with wrong speeds and a shifted interval |
| `evans.py` | program A: essential spectrum, bound for the eigenvalues, Evans function on boxes along the contour |
| `count.py` | program A: number of zeros from the boxes |
| `second` | program B: both pulses as a boundary value problem, eigenvalues by a scalar non-local operator; see `second/README.md` |
| `verify.sh` | runs everything, with controls that must fail |
| `logs` | outputs of the runs of 31 December 2026 and 1 January 2027; `matrices.npz` holds the matrices along the pulse |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
