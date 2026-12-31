/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Summary

/-! # The theorems as a physicist reads them

The output of this file must be the file `axioms.txt`: all statements, all definitions, all axioms.

**The model.**
* *Torus* (`Site L`, `aS`, `nb`, `del`): `L × L` cells of the honeycomb lattice, periodic in both directions, `2L²` sites. The cell `(i, j)`, `i, j` modulo `L`, has the A-site
  `x = i l₁ + j l₂` and the B-site `x + δ₁`; here `l₁ = (3/2, √3/2)`, `l₂ = (3/2, -√3/2)`, and the bonds have length one. The three neighbours of `x` are `x + δ₁` (same cell),
  `x + δ₂` (cell `(i, j-1)`) and `x + δ₃` (cell `(i-1, j)`), with `δ₁ = (1, 0)`, `δ₂ = (-1/2, √3/2)`, `δ₃ = (-1/2, -√3/2)` (`del k l` is the component `l` of `δ_k`).
* *Electrons* (`Conf`, `cE`, `dE`): a basis vector says which sites carry an electron with spin up and which carry one with spin down. `cE x s` is the matrix of `c_{x,s}`, `dE x s` its adjoint.
  The anticommutation relations are a theorem (`car`), not an assumption.
* *Hopping and repulsion* (`ham`): `H = -t ∑_{x,k,s} (c*_{x,s} c_{x+δ_k,s} + h.c.) + (U/2) ∑_z (n_z - 1)²`, `n_z = n_{z↑} + n_{z↓}`. An empty and a doubly occupied site cost `U/2` each, one pair of them `U`.
* *Density one* = half filling. The ensemble is grand canonical: the trace runs over all electron numbers, and the chemical potential `U/2` is contained in `(U/2) (n - 1)²`. `density_one` proves that the
  mean number of electrons is exactly one at every site, for every `L`, `β` and `U`.

**The conductivity.**
* *Current* (`curJ`): `J_l = i e t ∑_{x,k,s} (δ_k)_l (c*_{x,s} c_{x+δ_k,s} - c*_{x+δ_k,s} c_{x,s})`, `e` the charge. `charge_conservation` relates these operators to `i [H, n_z]`; `current_zero`: the mean current is zero.
* *Mean value and correlation in imaginary time* (`mean`, `corr`): `⟨X⟩ = Tr(e^{-βH} X)/Tr e^{-βH}`, `⟨X(τ) Y⟩ = Tr(e^{-(β-τ)H} X e^{-τH} Y)/Tr e^{-βH}`.
* *Formula of Kubo* (`kub`, `sigma`): with `K_{lm}(p) = L⁻² ∫_0^β e^{ipτ} ⟨J_l(τ) J_m⟩ dτ`,
  `σ_{lm}(p) = -(2/(3√3)) (1/p) [K_{lm}(p) - (e² t/L²) ∑_{x,k} (δ_k)_l (δ_k)_m ⟨D_{x,k}⟩]`, where `3√3/2` is the area of a cell and `D_{x,k}` the hopping operator of the bond.
* *Units*: `ħ = 1`, `β` is the inverse temperature, and `σ` is measured in units of `e²`: the value `(π/2) e²/h` of the semimetal is `e²/4` here (`h = 2π`).
* *Frequencies* (`Mats p`): `p > 0` is kept fixed while `β` runs through the numbers with `p β ∈ 2π ℤ`.
* *Order of the limits*: first the size `L → ∞`, then `β → ∞`, then `p → 0+`. Nothing is claimed about any other order.

**The numbers** (`Dl`, `Cw`): `Δ = √((U/2 - w)² - 2w²)`, `C = (U/2 + (√2 - 1) w)/Δ`, with `w = 3t`; `Δ_κ`, `C_κ` with `w = 3 t e^κ`.

**Not here**: the conducting side. That `σ = (π/2) e²/h` for small `U` is a theorem of Giuliani, Mastropietro and Porta; it is not formalised.
-/

open Matrix Finset Filter Topology ZeroConductivity

/-- **Zero conductivity.** Let `t > 0` and `U > 6 (1 + √2) t`. For every `ε > 0`: if the frequency `p` is small enough, then the inverse temperature `β` large enough, then the torus large enough,
every component of the conductivity is at most `ε`. -/
theorem zero_conductivity {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) :
    ∀ ε > 0, ∃ p0 > 0, ∀ p, 0 < p → p < p0 →
      ∃ β0, ∀ β ≥ β0, (∃ j : ℤ, p * β = 2 * Real.pi * j) →
        ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], ∀ l m, ‖sigma L e t U β p l m‖ ≤ ε :=
  conductivity_eps e ht hU

/-- **The same with limits.** If `σ^{β,L}(p)` has a limit `s1 p β` for `L → ∞`, this one a limit `s2 p` for `β → ∞`, and this one a limit `s` for `p → 0+`, then `s = 0`. (`conductivity_zero`: without any
assumption on the existence of limits the same holds for the upper limits of `|σ|`.) -/
theorem zero_conductivity_limits {t U : ℝ} (e : ℝ) (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (l m : Fin 2) {s1 : ℝ → ℝ → ℂ} {s2 : ℝ → ℂ} {s : ℂ}
    (h1 : ∀ p > 0, ∀ β > 0, (∃ j : ℤ, p * β = 2 * Real.pi * j) → Tendsto (fun n : ℕ => sigma (n + 1) e t U β p l m) atTop (𝓝 (s1 p β)))
    (h2 : ∀ p > 0, Tendsto (s1 p) (atTop ⊓ 𝓟 {β | ∃ j : ℤ, p * β = 2 * Real.pi * j}) (𝓝 (s2 p)))
    (h3 : Tendsto s2 (𝓝[>] 0) (𝓝 s)) : s = 0 :=
  conductivity_limits e ht hU l m h1 h2 h3

/-- **The formula of Kubo written with traces**, to compare `sigma` with the literature. -/
theorem kubo_with_traces (L : ℕ) [NeZero L] (e t U β p : ℝ) (l m : Fin 2) : sigma L e t U β p l m
    = -((2 / (3 * √3) : ℝ) : ℂ) * (1 / p) *
      (1 / (L : ℂ) ^ 2 * (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * p * τ) *
          (trace (NormedSpace.exp ((β - τ) • -ham L t U) * curJ L e t l * NormedSpace.exp (τ • -ham L t U) * curJ L e t m)
            / trace (NormedSpace.exp (β • -ham L t U))))
        - (e ^ 2 * t : ℂ) / (L : ℂ) ^ 2 * ∑ x : ZMod L × ZMod L, ∑ k, ((del k l * del k m : ℝ) : ℂ) *
          (trace (NormedSpace.exp (β • -ham L t U) * bondD cE dE (aS x) (nb x k)) / trace (NormedSpace.exp (β • -ham L t U)))) := rfl

/-- **No light is absorbed below `2Δ`** on the torus: if the current leads from a ground state `Ω` (energy `E₀`, the lowest one for all electron numbers together) to an eigenvector `ψ`
with energy `E`, then `E ≥ E₀ + 2Δ`. -/
theorem absorption_threshold {L : ℕ} [NeZero L] (hL : 2 ≤ L) {e t U : ℝ} (ht : 0 < t) (hU : 6 * (1 + √2) * t < U) (l : Fin 2)
    {Ω ψ : Conf (Site L) → ℂ} {E0 E : ℝ} (hΩ : ham L t U *ᵥ Ω = (E0 : ℂ) • Ω)
    (hmin : ∀ (φ : Conf (Site L) → ℂ) (E' : ℝ), φ ≠ 0 → ham L t U *ᵥ φ = (E' : ℂ) • φ → E0 ≤ E')
    (hψ : ham L t U *ᵥ ψ = (E : ℂ) • ψ) (h : star ψ ⬝ᵥ (curJ L e t l *ᵥ Ω) ≠ 0) :
    E0 + 2 * √((U / 2 - 3 * t) ^ 2 - 2 * (3 * t) ^ 2) ≤ E :=
  no_absorption hL ht hU l hΩ hmin hψ h

#check @zero_conductivity
#check @zero_conductivity_limits
#check @kubo_with_traces
#check @absorption_threshold

#check @theorem_two
#check @sigma_bound
#check @conductivity_eps
#check @conductivity_zero
#check @conductivity_limits
#check @no_absorption
#check @no_weight
#check @weight_bound
#check @weight_volume
#check @kubo_real
#check @selection_rule
#check @corr_bound
#check @pair_bound
#check @static_bound
#check @car
#check @density_one
#check @current_zero
#check @charge_conservation
#check @threshold_15
#check @gap_15
#check @zero_at_15
#check @small_torus
#check @matsubara
#check @two_sites
#check @two_sites_rule

#print Spin
#print CAR
#print sg
#print fa
#print fc
#print par
#print Conf
#print cE
#print dE
#print hop
#print num
#print bondD
#print cur
#print Site
#print siteEquiv
#print aS
#print nb
#print del
#print Op
#print ham
#print curJ
#print mean
#print corr
#print kub
#print sigma
#print Mats
#print Dl
#print Cw
#print gw
#print en
#print vec
#print quo
#print amp
#print Zs
#print muw
#print stat
#print reSig
#print wgt
#print hubbard
#print Ntot
#print IsState
#print lowest
#print sgnA
#print etaP
#print etaM
#print obs
#print H2

#print axioms zero_conductivity
#print axioms zero_conductivity_limits
#print axioms kubo_with_traces
#print axioms absorption_threshold
#print axioms theorem_two
#print axioms sigma_bound
#print axioms conductivity_eps
#print axioms conductivity_zero
#print axioms conductivity_limits
#print axioms no_absorption
#print axioms no_weight
#print axioms weight_bound
#print axioms weight_volume
#print axioms kubo_real
#print axioms selection_rule
#print axioms corr_bound
#print axioms pair_bound
#print axioms static_bound
#print axioms car
#print axioms density_one
#print axioms current_zero
#print axioms charge_conservation
#print axioms threshold_15
#print axioms gap_15
#print axioms zero_at_15
#print axioms small_torus
#print axioms matsubara
#print axioms two_sites
#print axioms two_sites_rule
