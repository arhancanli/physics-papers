# Unfrustrated easy-plane spin-1/2 magnets with one spin per unit cell have no magnetization plateau

Preprint, 1 January 2027. Hard-core bosons on Z^d, any dimension d, one site per unit cell, hopping t_r >= 0 of finite range,
interactions |V_r| <= 2t_r, uniform field. Equivalently spin-1/2 magnets with exchange that is not frustrated in the plane and
|J^z| <= |J^perp| on every bond, for example the Heisenberg antiferromagnet on the chain, the square and the cubic lattice.

**What is proved.** The ground state energy per site is a differentiable function of the density in (0,1): at zero temperature the
magnetization curve has no plateau between the two saturated states. The charge gap tends to zero at every such density on every
sequence of growing tori. For nearest neighbours the open lines <b* b> do not decay exponentially in space and imaginary time.
The theorem is about a model; a crystal with such a plateau cannot be described by it. Within exchange models the plateau needs frustration in the plane, a bond with |J^z| > |J^perp|, more than one spin per cell,
or a term outside the model.

**What is not proved.** That the magnet orders. A state without order and without a gap is not excluded, nor is exponential decay of
the lines at equal times alone.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## Files
- `no-plateau-easy-plane.pdf`, `.tex`: the paper
- `programs/gap_test.py`: gap at fixed particle number against the charge gap, the covariance bound behind it, rings with two hops
- `programs/box_test.py`: surface inequality for the open lines, box test, integral used for the decay
- `programs/verify.sh`: runs both, with controls that must fail; `programs/reference-output.txt`: its output here

All tests are in floating point on small systems. They illustrate the finite-volume lemmas and do not replace the proofs.

## Relation to earlier work
Order in the plane excludes a plateau. At density 1/2 such order is old (Kennedy, Lieb, Shastry 1988: V = 0 for d >= 2, Heisenberg
antiferromagnet for d = 3). For nearest neighbours and V = 0 order at every density was proved on the square lattice by K. Misaki (hexagonmath 2612.04243,
19 December 2026) and on the simple cubic lattice in our preprint `condensation-every-density` (23 December 2026) and by K. Misaki (2612.11577,
29 December 2026); Misaki proved in both cases also that the density is strictly increasing in the field. On the square lattice Misaki proved
(2612.06186, 22 December 2026, with Lean files) that the density is continuous in the field for -2t < V <= 2t, and order for some of these V and densities.
Wherever there is order, the absence of a plateau also follows from it.
A linear surface inequality for V = 0 is due to L. Heeney, M. Lis, K. Ryan and D. Ueltschi (arXiv:2612.37706, 22 December 2026).
The shifted gluing of the lattice is that of Y. Yao and M. Oshikawa (arXiv:1906.11662). Added here: every dimension, every density in
(0,1), all |V_r| <= 2t_r, without an assumption on the gap or on order.

License: CC BY 4.0
