# Auger electron or X-ray photon: the decay of a lithium-like ion with a K-shell hole in non-relativistic quantum electrodynamics, for large nuclear charge

Paper: `auger-or-x-ray.pdf` (source `auger-or-x-ray.tex`), 30 December 2026.

An atom with a hole in its inner shell sends out an X-ray photon or throws out an electron (the Auger effect). The textbook formula for the share of X-rays is Z^4/(Z^4 + const). This paper derives it, for one kind of ion and in one limit, from one Hamiltonian that contains the repulsion of the electrons and the quantised electromagnetic field.

**Limits, before the result.**
- Lithium-like ions only: three electrons, one of them missing in the K shell. Not neutral atoms.
- Z -> infinity with theta = alpha^3 Z^4 bounded, so that alpha -> 0. The theorem is purely asymptotic: its constants are not computed, and nothing quantitative follows for a given ion.
- No relativity and no spin-orbit coupling. For true ions near Z = 25 the spin-orbit coupling is as large as the splitting of the terms; in the limit it would be larger. The limit is one of the model (Pauli-Fierz), not of nature. For this reason the paper makes no comparison with yields of real ions.
- The ultraviolet cutoff is a multiple of Z^2 Hartree and moves with Z. There is no infrared cutoff.

**Results.** The ion starts in one of the six doublet terms of 1s 2l 2l' (the two quartets do not decay in this model on this time scale and are excluded). G_A is its Auger rate, theta G_X its X-ray rate, both in atomic units, and G = G_A + theta G_X >= g_0 > 0.
1. The whole wave function is known up to C (1+T)^2 Z^(-1/6) (log Z)^(1/2), where T is the time in atomic units.
2. After any fixed number s of lifetimes 1/G: the ion has not decayed with probability exp(-s); a free electron is found with probability (G_A/G)(1-exp(-s)), an X-ray photon with probability (theta G_X/G)(1-exp(-s)), up to errors that vanish for Z -> infinity. Among the ions that have decayed the share of X-rays tends to theta/(theta + theta_*), theta_* = G_A/G_X.
3. Both spectral lines have the full width G.
4. That all ions have decayed is proved only for T -> infinity slowly after Z -> infinity (T <= Z^(1/20)). For t -> infinity at fixed large Z only one side is proved: at least this share of X-rays, at most the complementary share of free electrons, up to C Z^(-1/7).

**Earlier work.** The rates and the formula are not new (Wentzel 1927, Burhop 1935, Bambynek and others 1972; for these ions Vainshtein and Safronova 1978, Gorczyca and others 2006). That the two decays influence each other a little was studied in atomic physics, without proofs, with both ways out coupled with each other: Davies and Seaton 1969, Armstrong, Theodosiou and Wall 1978, Haan and Cooper 1983, Alber, Cooper and Rau 1984, Jacobs 1985, and for exactly these lines Jacobs, Rogerson, Chen and Cowan 1985. In the limit of this paper all such corrections tend to zero. Simon (1971, 1973) proved the golden rule for autoionising (Auger) states without light. Lifetimes with quantised light, below the ionisation threshold: Bach, Froehlich and Sigal; Hasler, Herbst and Huber; Abou Salem and others. Closest in method: the extended weak coupling limit of Derezinski and De Roeck (2008). Section 1.8 of the paper says of each source what was read; the searches are listed at the end of this file.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

Quick check for readers: the second line below. It takes less than a second, needs no package besides Python 3, and compares the stored outputs with 108 numbers printed in the paper.

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about three minutes, up to 200 MB)

The last line must be `RESULT ALL PASSED`. Three controls must fail inside the script: half the Auger rate in the formula, electron and photon exchanged in the table of rates, and the two line widths exchanged. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/a1_rates.py` | first-order energies and rates of all terms (Slater-Condon rules) |
| `programs/a2_strings.py` | the same by second quantisation; the exact formula for 1s2p^2 2D and the identities behind it with 30 digits |
| `programs/b1_dynamics.py` | designed one-dimensional model, time steps: deviations from the theorem for lambda = 1/Z = .2 to .025 |
| `programs/b2_second_model.py` | second model (Chebyshev expansion): deviations, line shape, soft light of the free electron, four controls that must fail |
| `programs/b3_resolvent.py` | third model, closed resolvent, no discretised continuum: yield, survival, line width, four controls that must fail |
| `programs/figure.py` | draws `figure.pdf` (the limit formula, not a prediction) from the log of a1 |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

The programs b2 and b3 were written by AI systems that checked the paper, with other methods than b1. All numbers except those of the exact formula are ordinary floating point numbers. The models are tests that could have refuted the theorem; the proofs do not use them.

## Searches for earlier work (26 and 30 December 2026)

Question: a proof, for an atom coupled to the quantised field, in which the emission of an electron and the emission of a photon are possible at the same time. Words were searched separately, not as phrases.

| place | words | result |
|---|---|---|
| GitHub: repositories and issues changed since 25 October 2026, program code and documents | auger effect, auger decay, auger theorem, autoionization, fluorescence yield, pauli fierz, golden rule, branching ratio, atomic resonance, spontaneous emission, x-ray photon, inner shell, radiationless transition, embedded eigenvalue | programs and data; for the Pauli-Fierz model other questions (ultraviolet limit, unique continuation, density functionals); a Lean text on the line shape that follows from an assumed amplitude equation with one way out |
| lists of open problems with their solutions (physics-commons, open_quantum_problems, open-math-agents) | the same | nothing on this question |
| arXiv listings of December 2026 up to 25 December: math-ph, physics.atom-ph; 21 to 25 December also quant-ph, math.AP, math.SP | titles | nothing on this question |
| DataCite (arXiv, Zenodo and others), titles since June 2026 | auger, autoionization, fluorescence yield, pauli fierz, golden rule, embedded eigenvalue, weisskopf, lithium-like | nothing on this question |
| index of airr.science (3742 records) | auger, autoionization, fluorescence, pauli-fierz, golden rule, lifetime, inner shell, radiative, branching ratio, resonance | nothing on this question |
| Crossref | all references; the word lists above since June 2024 | the references; nothing else on this question |
| web search engines | Auger with quantised field, Pauli-Fierz, branching ratio, partial widths, large nuclear charge, interference of radiative emission and autoionisation | the works on mutual influence named above; no proof |
| OpenAlex | words and citing works | not searched (daily allowance used up on 26 and 30 December 2026). Instead, on 30 December 2026: 44 questions in DataCite (arXiv, Zenodo; 43 answered) and in Crossref, titles and abstracts since 2024, and fourteen of them for works since 1960 (thirteen answered by DataCite, all by Crossref): no proof of this kind found |

Not searched: MathSciNet, zbMATH, HAL (its search is closed to programs), and the full texts of closed journals.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
