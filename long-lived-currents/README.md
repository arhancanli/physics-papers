# Exponentially long-lived current states in rings of quantum rotors: lower bounds from the energy of a phase twist

| file | content |
|---|---|
| `current-states.pdf`, `current-states.tex` | the paper (version 1) and its source |
| `programs/` | tests, controls, logs of our run, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Temperature zero, d = 2 or 3, S = L^(d-2), an isolated system.

1. A periodic array of quantum rotors (U/J < 4.82 in two dimensions, 9.64 in three) or of half-filled hard-core bosons on L^d sites is
   threaded by a flux that is itself a quantum variable with capacitance C and an inductance. For each allowed number k of flux quanta there is
   one constructed state whose flux leaves its interval before time t with probability at most (eps t)^2. 1/eps grows like exp(c sqrt(C J S)).
2. Without flux: m large islands, each with one phase and charging energy U_e, joined to a ring by arrays of rotors. For each allowed winding
   number there is one constructed state that keeps it in the same sense, and 1/eps grows like exp(c sqrt(J S/U_e)). If the capacitance of an
   island is proportional to L^2 this is exp(cL) for d = 2 and exp(c L^(3/2)) for d = 3.
3. Without Josephson coupling the flux, and the winding of states whose phase differences lie between 0 and pi, are lost after a time that is
   only a power of C or 1/U_e.

The barrier is the known lower bound for the energy of a phase twist, proved in two earlier papers (`rotor-twist`, `finite-twist`). The decay
estimate is standard. That a ring with small kinetic impedance keeps its current is a known criterion; proved here is the barrier of the
interacting array at a fixed U/J, for the full Hamiltonian.

## Limits

- One state for each winding, not every state. No heat, no bath, no quasi-particles, no upper bound for the life.
- The magnetic field is a single mode. The cross-sections are periodic; free edges are not covered.
- The large islands are assumed to be perfectly superconducting, with a capacitance that grows faster than their size.
- In the ring of islands a current is proved for every allowed winding only for U/J < 1.20 (d = 2) and 2.41 (d = 3); for larger U/J, up to
  4.82 and 9.64, for at least one winding number.
- The homogeneous ring without flux and without large islands is open. The paper names a lemma that is missing.
- The size L from which the statements for rotors hold is not computed. For a real metal ring no life is claimed.
- The search for earlier work was limited; several papers were read in abstract only. No human specialist has reviewed the proofs.
