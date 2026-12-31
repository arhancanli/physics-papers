# Nerve impulses of Hodgkin and Huxley: second program

Independent verification of the stable fast impulse and proof of the unstable slow impulse, 1952 functions and constants, 18.5 C. All checks were made by AI; no human specialist has read them.

Equations (z = t + x/theta, K = 2 R2 C theta^2/a per ms, C = 1): V''/K - V' - G(V,n,m,h) = 0, w' = phi(alpha_w(1-w) - beta_w w), phi = 3^1.22; G = 36 n^4(V+12) + 120 m^3 h(V-115) + 0.3(V-10.613).

## What is proved
1. Fast: an impulse exists with |K - 10.438051060101150| <= 3.9e-10. Under hypothesis (H) below the linearisation has in Re lam >= -0.44 per ms exactly one eigenvalue, lam = 0, algebraically simple; the essential spectrum lies left of that line (ball arithmetic).
2. Slow: an impulse exists with |K - 0.940997026810616| <= 3.7e-13 (5.6243 m/s for a = 238 um, R2 = 35.4 ohm cm). Under (H) there are in Re lam >= -0.25 per ms exactly two eigenvalues, both simple: 0 and one real number between 4.4 and 4.7.

## Method (no shooting, no Evans function)
* cert_profile.py: states at all block points and K are unknowns of one system; Taylor flows in ball arithmetic; approximate inverse of the whole matrix; componentwise Newton-Krawczyk test and Brouwer's theorem. The ends lie on the unstable and stable manifold of rest (isolating block with cone conditions).
* cert_count.py: the gates are eliminated (they solve scalar linear equations). With v = exp(-Kz/2)u the voltage satisfies (1 + A(lam))v = 0 in L^infinity, A = E*[(g-c) + sum G_i T_i(lam)], E(x) = q exp(-kap|x|). A is compared with a finite-rank operator (interpolation on 901 points) by Rouche's theorem for operator functions (Gohberg and Sigal 1971); all norms are row sums of positive majorants. The contour is bounded by the numerical range in the weighted space.
* The rest state: Hurwitz determinants for Re rho = 0, a sign argument for Re rho = K/2.

## Arithmetic
Flows, end blocks, rest state: python-flint balls. The matrix products of the existence test are in double precision; 3e-13 |C||A|v is added for their rounding errors (IEEE sums and products only). Linear algebra and matrices M(lam): IEEE double precision, computed with derived rounding bounds under
(H) sums, products, quotients and square roots of real numbers follow the IEEE standard, the library functions exp, cos, sin, log, arctan and the quotient, modulus, square root and exponential of complex numbers are exact to 4 units in the last place (for complex numbers relative to the modulus), a computed matrix product satisfies the usual error bound, the phase of a computed determinant is correct to 0.1.
From (H) the rounding error of a row of M is at most 4.9e-10; the quadrature error is printed (at most 1.6e-6); 5e-6 per row is allowed for both. This is weaker than interval arithmetic. checks.py compares columns with 120-bit values (a test, not a bound).

## Run
PY=/path/to/python ./verify.sh   (about 5 minutes, below 280 MB; ends with ALL CHECKS PASSED)
Inputs: data/fast.npz, slow.npz (approximate impulses, made by make_inputs.py), grid_*.npy (made by regrid.py). They are only centres and grids; nothing in the proof depends on how they were found.
evans_float.py: the same counts from an Evans function, in floating point only (a comparison, no proof).
Controls that must fail: speed parameter one per cent too large (refused); half the sodium conductance with the same centre (refused); sign of the m-coupling reversed in the upstroke, -0.5 < z < 0.3 ms (count 0, although lam = 0 must be there for a true impulse; the same damage after the peak, 0.3 < z < 0.9, leaves the count at 1); line Re = 0.3 for the fast impulse (count 0).
The equations with half the sodium conductance have an impulse of their own at K = 5.741507 (floating point): the control shows that the certificate belongs to the stated equations, not that conduction fails.
