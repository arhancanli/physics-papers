# Check programs

The proofs in the paper do not use these programs. They test the algebra on small systems. The second table names the wrong variants, which must fail.

| file | content |
|---|---|
| `models.py` | lattices, hopping matrices, the spin Hamiltonian as a matrix, parities |
| `check_spectrum.py` | the parity rule and the number of ground states (Lemmas 3.2 and 3.3, Table 1) |
| `check_trimer.py` | three spins 1/2 as one site (Section 5) |
| `check_vortex.py` | the spin of a vortex and the cost of a pair (Section 6, Table 2) |
| `run_all.sh` | runs the three programs and compares the result lines |
| `output/` | the output on our machine |
| `requirements.txt` | the version of numpy that we used |

| part | what is tested | wrong variant |
|---|---|---|
| spectrum A | the parity rule against a reordering of all Majorana operators, all tori up to 6 x 6 | the rule for one flavour |
| spectrum B | all 4096 levels of the spin Hamiltonian plus mu S^z on six sites against the fermion levels; multiplicity of the ground state | the rule for one flavour; fermions without spin |
| trimer A | the operators T and t on three spins 1/2, time reversal, norms | |
| trimer B | bond and path terms as matrices for six and nine spins | the operator t^1 in place of T^1 |
| trimer C | removing sites never lowers the ground-state energy, all 63 nonempty sets on two six-site tori | |
| vortex A | total spin of d triplets of zero modes, d = 1 and 3 | d = 2 and 4, integer spin |
| vortex B, C | two vortices on tori: cost, low modes, S^z near one vortex | J'/J = 2.5, where the Chern number is 0 |

Rounding errors make the last digits of very small numbers differ between machines.
