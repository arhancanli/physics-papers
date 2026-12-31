# Method of `boxes.cpp`: condition (C) of the paper, by interval arithmetic
31 December 2026. Made and read by AI systems; no human specialist has checked it. The program, its method and its bounds were made without use of the code of `../cert.cpp`; only the notation agrees.
## 1. Statement
Notation of the paper, Sections 3 and 5; integrals over the Brillouin zone (L = infinity).
STATEMENT. Let J/t = 0.3 and delta in [0.174, 0.346], or J/t = 0.4 and delta in [0.25, 0.333]. Then every solution (mu, d) of (G1), (G2) at every temperature 0 <= T <= J/4 satisfies B < 0 and M = A_2 - B > 0.
Every solution means: every (m,y,T) that satisfies the two equations. T = 0 means the limits theta = 1/E. For T > J/4 no condition is needed (Proposition 4.3 of the paper). The other program, ../cert.cpp, confirms the smaller intervals [0.19, 0.32] and [0.28, 0.32]. Outside the intervals the condition fails at T = 0: M/t = -0.198 at delta = 0.15 (J/t = 0.3), -0.023 at 0.24 and -0.047 at 0.35 (J/t = 0.4) (floating point, ../logs/second_run_c.log).
## 2. Unknowns and a priori bounds
Units tau = 1; m = -mu, y = d/tau, T in units of tau = t delta. j = J/t, 2 tau/J = 2 delta/j. The equations read: de(m,y,T) := <xi theta> = delta and K(m,y,T) := <(c_1-c_2)^2 theta> = 2 delta/j if y > 0, K <= 2 delta/j if y = 0. No equation is solved: the box of all (m,y,T) is covered.
- m > 0: de is odd in m (k -> k + (pi,pi)) and increasing (B3), and delta > 0. m < 1.6: de(1.6,y,T) > d1 on all of the (y,T) rectangle (mode "face"), and de increases in m.
- theta <= 1/E <= 1/|D| gives K <= <|c_1-c_2|>/(2y) = (4/pi^2)/y, so y <= (2/pi^2) j/delta. theta <= 1/(2T) gives K <= 1/(2T), so T <= j/(4 delta), that is J/4.
## 3. Coordinates
u = (k_1+k_2)/2, v = (k_1-k_2)/2, C = cos u cos v, S = sin u sin v: c_1+c_2 = 2C, c_1-c_2 = -2S, c_1c_2 = C^2-S^2, c_1^2+c_2^2-1 = 2C^2+2S^2-1. So xi = m-4C, z := E^2 = xi^2+16y^2S^2, and the four integrands are theta times
 xi (de), 4S^2 (K), C^2+3S^2-1 (M; cos 2k_1 is replaced by its mean with cos 2k_2), C^2-S^2 (B).
The mean over the zone is the mean over (u,v) in [0,pi/2]^2 and over the two signs C -> +C, -C (reflections of u and v; u -> pi-u). Everything is symmetric in u <-> v: only squares with v <= u are used, off-diagonal ones with weight 2.
## 4. Bounds (x = E/2T; theta as a function of z and T)
(B1) theta(z,T) = 4T sum_{n>=0} 1/(w_n^2+z), w_n = (2n+1) pi T: completely monotone in z. So theta, g_1 := -theta_z, g_2 := theta_zz are positive, decreasing and convex in z; at z = 0 they are 1/(2T), 1/(24T^3), 1/(120T^5), and |theta_zzz| <= 17/(6720T^7).
(B2) theta = tanh x/E, g_1 = (tanh x - x sech^2 x)/(2E^3), g_2 = (3 tanh x - 3x sech^2 x - 2x^2 sech^2 x tanh x)/(4E^5). The numerators increase in x: derivatives sech^2 x, 2x sech^2 x tanh x, 2x sech^2 x (tanh x - x sech^2 x + 2x tanh^2 x). So all three DEcrease in T at fixed z; at T = 0 they are 1/E, 1/(2E^3), 3/(4E^5).
 For small x also: theta >= (1-x^2/3)/(2T), g_1 >= 1/(24T^3) - z/(120T^5), g_2 >= 1/(120T^5) - 17z/(6720T^7) (convexity). The better bound is taken.
(B3) xi theta increases in xi: derivative (tanh x/E)(1-xi^2/E^2) + (xi^2/E^2) sech^2 x/(2T) >= 0. Its modulus decreases in |D| and T and is <= 1.
(B4) FIRST ORDER. On a square Q and for all parameters in a box, (B1)-(B3) at two corners give the range of each integrand.
(B5) SECOND ORDER. Q with half side h = pi/2^(L+2): mean_Q f = f(centre) + (h^2/6)(f_uu(p) + f_vv(q)) for two points p, q of Q (midpoint rule with remainder in u at fixed v, then in v); h^2/6 = pi^2/(96 4^L). f_uu and f_vv are enclosed SEPARATELY on Q (p and q differ) from
 C_u = -e, C_v = -g, S_u = g, S_v = e, e = sin u cos v, g = cos u sin v; C_uu = C_vv = -C, S_uu = S_vv = -S; z_u = 8 xi e + 32y^2 S g, z_uu = 32e^2 + 8 xi C + 32y^2(g^2-S^2), v: e <-> g;
 (w theta)_uu = w_uu theta - 2 g_1 w_u z_u + w (g_2 z_u^2 - g_1 z_uu). (Second sign: C -> -C in xi.) The value at the centre is enclosed for all parameters of the box by (B1)-(B3). The program intersects (B4) and (B5).
(B6) NODES (only boxes that contain T = 0, y > 0). On v < u the map (u,v) -> (xi, D = 4yS) is injective (C+S = cos(u-v), C-S = cos(u+v)) with Jacobian 16y(sin^2 u - sin^2 v). If a, b are the lengths of the ranges of xi and D on Q for fixed parameters, then
 int_Q theta <= int_Q 1/E <= (1/min J) int over the CENTRED rectangle a x b of 1/r = (1/min J)(2a arsinh(b/a) + 2b arsinh(a/b)) (1/r is even and decreasing in each coordinate; the last integral in polar coordinates is exact). Divided by the area of Q, with J ~ y and b ~ y, this decreases in y: smallest y of the box is used.
(B7) A box with y = 0 AND T = 0 in it has no upper bound for theta; it can only be excluded (doping, or K too large).
Integrals: squares are divided until the excess of the enclosure over its value at the centre is small against the parameter box (at most 2^15 squares per side). This choice affects only the quality, not validity.
Arithmetic: doubles rounded to nearest; after EVERY operation the bound is moved outward by |x| 2^-52 + 1e-300, which is at least one unit in the last place. cos, sin, exp are own series with remainder (exp: table and Taylor polynomial of order 6, error 1e-14 relative); log only proposes a value that is then verified with exp. No library function except the correctly rounded sqrt enters a bound.
## 5. Boxes and coverage
Root [0,1.6] x [0, y_max] x [0, T_max], 32 parts in m; every box is halved in the direction that helps most. A leaf closes for one of six reasons: doping below or above the interval; K > 2 delta/j; K < 2 delta/j (only if y > 0 on the whole box); T > J/4; certified (M_low > 0 and B_up < 0). One run treats the whole doping interval: no slices.
The program prints the tree and all enclosures. check.py (exact rational arithmetic) rebuilds the tree, so a hole is impossible, decides every verdict again from the printed numbers, and checks the root box, the 32 parts and the face m = 1.6.
## 6. How to run
`../verify.sh` checks the stored trees (`../logs/trees.tar.gz`) in exact arithmetic with `check.py` and computes some parts again; `FULL=1` computes all. Alone: `run.sh OUT a`, `run.sh OUT b` (the two intervals), `run.sh OUT c` (point values and damaged programs), `control_check.sh OUT` (damaged logs must be refused).
