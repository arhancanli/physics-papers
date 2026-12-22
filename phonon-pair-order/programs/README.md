# Programs for "Long-range order of phonon-bound electron pairs in a lattice model of Jahn-Teller molecules"

Python 3.12 or newer with the packages in `requirements.txt`. In this folder:

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4      # 4 = number of processes at a time; a few minutes; last line: ALL VERIFIED

`verify_all.sh` runs everything below in 19 small independent parts, several at a time (one thread each), writes the output to `out/`
and compares it with the reference logs in `logs/`. It ends with ALL VERIFIED only if every program succeeds, the two programs for the
molecule agree, and every control is refused. The comparison with the logs (`compare_logs.py`) asks for the same words and for numbers
that agree up to 2e-4 absolute plus 2e-4 relative, because the last digits depend on the computer and the libraries.

No proof in the paper depends on these programs.

| program | content |
|---|---|
| `molecule_a.py weak`, `molecule_a.py strong` | Table 1, program A: binding energy, Delta, J_0, c_Phi for increasing cut-off n on the total number of phonons |
| `molecule_b.py weak`, `molecule_b.py strong` | the same, program B, written separately |
| `compare_programs.py` | the last lines of A and B agree within 1e-4 |
| `two_molecules.py` | J_0 and Delta from two molecules with real electrons, without the mirror map, against the words of one molecule at the same cut-off (2 for each mode) |
| `exact_identities.py` | rational arithmetic: formula (1.6), the amplitudes and excitation energies of Section 10; one wrong formula is refused |
| `constants.py` | the integrals I, K of (2.6) and the zero tau_0 of (2.7) |
| `one_orbital.py` | Remark 10.5: Delta > 1 for one orbital, from the formula and from a truncated matrix |
| `rows.py` | parameters of the table, cut-offs, controls, and the rule by which a line is accepted |

`molecule_a.py strong 4` or `molecule_a.py control 2` computes only that row or that control, `two_molecules.py 1` only the first line.
Without the number everything runs in one process. If the operating system stops a part because memory is short (exit status 137),
`verify_all.sh` repeats it alone and says so.

A line of the table is accepted only if the two levels with two and four electrons are the lowest ones (H1), and if E(3)-E(2), Delta and
J_0 change by less than 0.15 per cent at the last step in n. Lines with Delta >= 1 are marked: there (H2) fails.

Controls (`molecule_a.py control`, `molecule_b.py control`): a molecule without phonons, U = 7 g^2/omega, g/omega = 0.7, and a cut-off
that is too small (n = 6 at g/omega = 1). Each must be refused for the right reason; the program then prints REFUSED and exits with status 1.
