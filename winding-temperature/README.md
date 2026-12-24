# Winding states of quantum rotors at a fixed positive temperature: exponential lower bounds for their life

| file | content |
|---|---|
| `winding-temperature.pdf`, `winding-temperature.tex` | the paper (version 1) and its source |
| `programs/` | programs for the tables, two separate sets of tests, controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

- Author: Arhan Canli
- Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
- Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

The model: rotors with charging energy (U/2) n^2 and coupling J between neighbours, on a ring of N layers with a periodic cross-section
of L^(d-1) sites, at a fixed temperature T > 0. The winding number is the number of turns of the means of exp(i theta) over slabs of L/2 layers.

1. d = 3, long rings, (U, T) in an explicit range (T < 1.97 J for U to 0, U < 7.91 J for T to 0; T < 1.89 J at U = J): the Gibbs state conditioned on
   winding number k, k^2 <= c N/L, keeps it for a time exp(cL)/J at least. The winding numbers of the Gibbs state itself at the times 0 and t agree
   except with probability (1 + J|t|) exp(-cL).
2. Current: the mean current of a SINGLE winding state is between (2 s_* - 1) and 1 times the classical value, up to small corrections. The lower bound
   is positive only for s_* > 1/2, which needs U < 1.59 J, T < 0.989 J and T > 0.136 U, and only in large rings: from about 3 10^10 sites on at
   U = T = 0.1 J. In the rings of Table 3 the lower bound for the current is negative. In the rest of the range
   some state among several windings has a current.
3. Equal sides, d = 3: a life exp(c (J/T) L ln L) for every fixed winding. A statement of principle: the proof needs L above 10^150000.
4. d = 2: finite sizes only, with content up to a few per cent of J (Table 5). The expected power law in L is open.

## Limits

- There is no upper bound for the life. The curves in Figure 1 are boundaries of the proof, not phase transitions.
- The total current is of the order J L for fixed k and N/L; its density goes to zero.
- Rotors only, isolated, periodic cross-section: no bath, no disorder, no electrons. Nothing is said about a real sample.
- The tables are floating-point values; the searches behind them are not exhaustive. The search for earlier work was limited. No human specialist has reviewed the proofs.
- The case of energies just above the ground state is a separate paper (folder `winding-states`), whose classical lemma is used for equal sides and proved again in the appendix.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # about 3 minutes: runs everything again; last line: ALL VERIFIED

The proofs use no computer. The paper was compiled with tectonic (`tectonic winding-temperature.tex`).
