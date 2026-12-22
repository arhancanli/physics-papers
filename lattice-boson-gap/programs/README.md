# Programs

Run everything with `sh verify_all.sh python3`. The last line must be `RESULT verify_all PASS`.
Each part is independent, uses one processor core and at most about 700 MB.
A single part: `sh verify_all.sh python3 PART`, with a name from the first column.

| part | program | what it does | time |
|---|---|---|---|
| `constants` | `constants_a.py`, `constants_b.py`, `controls.py` | check every line of `table.txt` with two interval arithmetics that share no code; then all altered lines must be refused by both | seconds |
| `models` | `illustrate_fock.py models` | Theorem 1.2 on 21 random examples | seconds |
| `band` | `illustrate_fock.py band` | the flat band on eleven tori | 10 s |
| `projected` | `illustrate_fock.py projected` | gaps of the band-projected two-body model, filling 1/2; last line: a thin torus, where no bound is claimed | 40 s |
| `chern` | `illustrate_fock.py chern` | Chern number of the flat band at six fluxes | seconds |
| `four` | `illustrate_fock.py four` | full two-body model, four bosons, flux 1/3, U = t and hard core | 20 s |
| `lemmas` | `illustrate_tensor.py lemmas` | Lemmas 4.1 and 4.2 on 15 random examples | seconds |
| `full_two`, `full_three` | `illustrate_tensor.py full two`, `full three` | the constants A_i and the bound E_* on eight small tori | 20 s |
| `graphene` | `illustrate_tensor.py graphene` | the operator G for chiral twisted bilayer graphene | seconds |

Only `constants` belongs to the proof. All other parts are floating-point illustrations.

`table.txt` lists every certified number of the paper. `reference/` holds the output of each part.
`verify_all.sh` compares new output with it. The certified parts must agree character by character.
The floating-point parts must end with `OK`; if a printed digit differs from the reference, which can happen
with another version of the numerical libraries, the script says so and does not count it as a failure.

Tested with Python 3.12, mpmath 1.4, numpy 2.5, scipy 1.18.
