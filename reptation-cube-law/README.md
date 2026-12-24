# The N^3 law of reptation in the repton model: relaxation time, viscosity and the order of the correction

Arhan Canli

| file | content |
|---|---|
| `reptation-cube-law.pdf`, `reptation-cube-law.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | numerical checks; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs were made by AI systems; no human specialist has checked them.

## What the paper proves

One long chain molecule lies in a fixed net of obstacles. It cannot move sideways; it creeps along its own length and forgets its shape only at its ends
(reptation, de Gennes 1971). The repton model (Rubinstein 1987) is the usual lattice version. A chain has N pieces and n = N - 1 links; an end can enter
z neighbouring cells (z = 6 for the cubic net in space); every allowed elementary move has rate 1. c and C are positive constants that depend on z only.

1. Theorem 1.1: for long chains the longest relaxation time is tau = (z/pi^2) N^3 (1 - delta), where delta lies between c/sqrt(N) and C/sqrt(N).
2. Theorem 1.2: for long chains the viscosity divided by the elastic modulus is (z/12) N^3 (1 - delta'), where delta' lies between c/sqrt(N) and C/sqrt(N).
3. Theorem 1.3: to leading order delta : delta' = 2 : 3.
4. Corollary 1.4: the exponent read off between two long lengths N and B N, with B a large fixed ratio, is larger than 3 and tends to 3.
5. Theorem 1.5: on the time scale N^3 the stress relaxation function tends to the function of Doi and Edwards.

The law, the leading constants and the order of the corrections were known in physics, from arguments and from computations. The factor z was conjectured by
Rubinstein (1987) and tested numerically by Paessens (2003). The exact slow variable behind the proof is in substance due to Buhot (2005). What is added is a proof.

## What is not shown

- Anything about a melt of many chains. There is one chain, the net is fixed, no constraints are released and the tube does not react.
- Anything about a chain that avoids itself, about hydrodynamics or chemistry.
- The exponent 3.4 that is measured in melts. Values of 3.2 to 3.4 at accessible lengths are known from numerical work on this model; they are not proved here.
- Anything for a chain of given length: the constants c, C and the smallest length are not computed.
- The limit of sqrt(N) delta', not even that it exists. The paper names an expected value and says that it is not proved.

Some of the older papers could be read only as abstracts; the paper says which.

## How to run the programs (this does not verify the proofs)

The proofs use no computer. The programs are numerical tests in floating point.

| program | what it does |
|---|---|
| `exact_chain.py` | gap and viscosity for chains of up to 12 links by linear algebra (upper half of Table 1); compares the full chain with the tagged link (Lemma 2.1) on short chains |
| `identities.py` | the exact identities of the proof on chains of up to 9 links, written separately |
| `main_term.py` | the main term of the lower bound (formula (6.5)) against its limit, up to n = 10^6 |
| `chain_mc.c`, `run_mc.sh` | simulation of one chain in equilibrium (lower half of Table 1, Figure 2); at n = 200 the runs are too short for the relaxation time, which is not used there |
| `verify_all.sh` | runs the checks |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 logs    # looks at the reference logs only; last line LOGS COMPLETE
    sh programs/verify_all.sh python3         # about half a minute, one thread, below 250 MB; last line ALL CHECKS PASSED
    sh programs/run_mc.sh                     # all simulations of the paper, about an hour, one thread, 2 MB

A C compiler is needed for the simulation. The paper is compiled with `tectonic reptation-cube-law.tex`.
