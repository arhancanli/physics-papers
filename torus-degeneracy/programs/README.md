# Programs

Run everything with `sh verify_all.sh python3`. The last line must begin with `RESULT verify_all PASS`.
Each part is independent, uses one processor core and less than 700 MB.
A single part: `sh verify_all.sh python3 PART`, with a name from the first column.

| part | program | what it does | time |
|---|---|---|---|
| `constants` | `constants_a.py`, `constants_b.py`, `controls.py` | check every line of `table.txt` with two interval arithmetics that share no code; then all altered lines must be refused by both | seconds |
| `band` | `illustrate_a.py band` | Theorem 2.1 on twelve tori | seconds |
| `two` | `illustrate_a.py two` | two-body repulsion: number of zero-energy states and next energy, projected and full model, hard core (Table 2) | 20 s |
| `three` | `illustrate_a.py three` | the same for three-body repulsion | 35 s |
| `chern` | `illustrate_a.py chern` | Chern numbers of the band and of the ground states over the torus of twists | 20 s |
| `wrong` | `illustrate_a.py wrong` | controls: hopping without the signs, flux 1/2 | seconds |
| `counts` | `illustrate_b.py counts` | the count on the continuum torus, 18 cases; three particles on a larger torus | seconds |
| `pair` | `illustrate_b.py pair` | Lemma 7.1: the spectrum of the pair operator | seconds |
| `theta` | `illustrate_b.py theta` | the explicit states of Section 5: periodicity, order of vanishing, independence; one control | seconds |
| `sampled` | `illustrate_b.py sampled` | Lemma 4.2, and the spectra of the projected lattice model from both programs | seconds |
| `lens` | `illustrate_b.py lens` | Section 8: the three Gaussian integrals and the operator inequalities on small tori | 60 s |
| `pullback` | `illustrate_b.py pullback` | Section 8: the averaged pull-back with the map W_R as a matrix; one control | 40 s |

Only `constants` belongs to the proof. All other parts are floating-point illustrations.

`table.txt` lists every certified number of the paper. The torus gap 0.4716 is an input here; its certificate and its
three programs are published with the companion paper `laughlin-contact-gap`. `reference/` holds the output of each part.
`verify_all.sh` compares new output with it. The certified parts must agree character by character.
The floating-point parts must end with `OK`; if a printed digit differs from the reference, which can happen
with another version of the numerical libraries, the script says so and does not count it as a failure.

Tested with Python 3.12, mpmath 1.4, numpy 2.5, scipy 1.18.
