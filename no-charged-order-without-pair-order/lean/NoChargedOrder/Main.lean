/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Extra

/-!
# No charge-`4e`, triplet or `d`-wave order without on-site pair order in the attractive Hubbard model with equal spin populations

The definitions that a reader has to check are few:

* `Spin` (file `Car`), `sg`, `fa`, `par`, `Conf`, `cE` (file `Fock`): the electron operators as matrices on the Fock space of a finite set `Λ` of sites
  (`car` proves the anticommutation relations);
* `b`, `num`, `Ham`, `rho`, `Attractive` (file `Model`): on-site pairs, numbers, the Hamiltonian, `e^{-βH}`, the assumptions on the couplings;
* `avg`, `G` (file `State`): `⟨X⟩ = Tr (ρ X) / Tr ρ` and `G(y,x) = ⟨b*_y b_x⟩`;
* `P0`, `gs`, `gsN` (files `Ground`, `GroundState`): the normalised state `e^{-TH} (B*)^m |0⟩`, `B = ∑ b_x`;
* `LocalAlg` (file `Local`), `Nop`, `HasType` (file `Order`): the operators of a region, the particle numbers, "`O` removes `p` up and `q` down electrons".

`IsState A U J ρ`: `ρ` is one of the two states of the paper, (a) equilibrium at any temperature `1/β > 0`, or (b) the ground state with `m` up and `m` down
electrons that is the limit of `e^{-TH} (B*)^m |0⟩` (`ground_state` proves that this limit exists and is a ground state with these numbers).
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate Nat Matrix.Norms.L2Operator

namespace NoChargedOrder

/-- **The states of the paper** for the Hamiltonian `Ham A U J`: (a) the equilibrium states `e^{-βH}`, `0 < β < ∞`; (b) for `1 ≤ m ≤ |Λ|` the limit of the normalised
states `e^{-TH} (B*)^m |0⟩`, `T → ∞`: a ground state with `m` up and `m` down electrons. -/
inductive IsState {Λ : Type} [LinearOrder Λ] [Fintype Λ] (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ → Prop
  | equilibrium (β : ℝ) (hβ : 0 < β) : IsState A U J (rho β A U J)
  | ground (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ Fintype.card Λ) (ρ : Matrix (Conf Λ) (Conf Λ) ℂ) (hρ : Tendsto (fun T : ℝ => gsN T m A U J) atTop (𝓝 ρ)) : IsState A U J ρ

section
variable {Λ : Type} [LinearOrder Λ] [Fintype Λ] {A : Matrix Λ Λ ℂ} {U : Λ → ℝ} {J : Λ → Λ → ℝ} (h : Attractive A U J) {ρ : Matrix (Conf Λ) (Conf Λ) ℂ}
  (hρ : IsState A U J ρ)
include h hρ

theorem IsState.pairState : PairState ρ := by
  cases hρ with
  | equilibrium β hβ => exact equilibrium_pairState h hβ
  | ground m hm hm' _ hρ => exact ground_pairState h m hm' ρ hρ

/-- `G(y,x) = ⟨b*_y b_x⟩` is real and symmetric, `0 ≤ G ≤ 1`. -/
theorem pair_correlation (y x : Λ) : avg ρ ((b y)ᴴ * b x) = (G ρ y x : ℂ) ∧ 0 ≤ G ρ y x ∧ G ρ y x ≤ 1 ∧ G ρ y x = G ρ x y :=
  have p := IsState.pairState h hρ
  ⟨avg_pair p y x, G_nonneg p y x, G_le_one p y x, G_symm p y x⟩

/-- **Equation (1.2)**, one electron: `|⟨c*_{yσ} c_{xσ}⟩|² ≤ G(y,x)`. -/
theorem hubbard_one_electron (y x : Λ) (s : Spin) : ‖avg ρ ((cE y s)ᴴ * cE x s)‖ ^ 2 ≤ G ρ y x := one_electron (IsState.pairState h hρ) y x s

/-- **Equation (1.3)**, a pair of any shape: `|⟨c*_{y↑} c*_{y'↓} c_{x'↓} c_{x↑}⟩|² ≤ G(y,x) G(y',x')`. -/
theorem hubbard_electron_pair (y y' x' x : Λ) : ‖avg ρ ((cE y .up)ᴴ * (cE y' .dn)ᴴ * cE x' .dn * cE x .up)‖ ^ 2 ≤ G ρ y x * G ρ y' x' :=
  electron_pair (IsState.pairState h hρ) y y' x' x

/-- **Equation (1.4)**, a quartet: `0 ≤ ⟨b*_y b*_{y'} b_{x'} b_x⟩ ≤ 2 [G(y,x) G(y',x') + G(y,x') G(y',x)]`. -/
theorem hubbard_quartet (y y' x' x : Λ) : 0 ≤ (avg ρ ((b y)ᴴ * (b y')ᴴ * b x' * b x)).re ∧ (avg ρ ((b y)ᴴ * (b y')ᴴ * b x' * b x)).im = 0 ∧
    (avg ρ ((b y)ᴴ * (b y')ᴴ * b x' * b x)).re ≤ 2 * (G ρ y x * G ρ y' x' + G ρ y x' * G ρ y' x) := by
  obtain ⟨h1, h2⟩ := quartet (IsState.pairState h hρ) y y' x' x
  rw [Complex.le_def] at h1
  exact ⟨by simpa using h1.1, by simpa using h1.2.symm, h2⟩

/-- **Theorem 2.1**, groups of pairs: for `P = ∑ f_x b_x`, `Q = ∑ g_x b_x` with weights `f, g ≥ 0`, not all zero, and `r` the smaller one of the numbers of sites with
`f_x ≠ 0` and with `g_x ≠ 0`: `⟨(Q*)^k P^k⟩ ≤ k! ∏_{j<k} (1 - j/r) ⟨Q* P⟩^k`. -/
theorem hubbard_groups (f g : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (r : ℕ)
    (hr : r = min (univ.filter fun x => f x ≠ 0).card (univ.filter fun x => g x ≠ 0).card) (hr0 : 0 < r) (k : ℕ) :
    0 ≤ (avg ρ ((∑ x, (g x : ℂ) • b x)ᴴ ^ k * (∑ x, (f x : ℂ) • b x) ^ k)).re ∧
    (avg ρ ((∑ x, (g x : ℂ) • b x)ᴴ ^ k * (∑ x, (f x : ℂ) • b x) ^ k)).re
      ≤ k ! * (∏ j ∈ range k, (1 - (j : ℝ) / r)) * (avg ρ ((∑ x, (g x : ℂ) • b x)ᴴ * ∑ x, (f x : ℂ) • b x)).re ^ k := by
  obtain ⟨h1, h2⟩ := groups (IsState.pairState h hρ) f g hf hg r hr hr0 k
  rw [Complex.le_def] at h1
  exact ⟨by simpa using h1.1, h2⟩

omit hρ in
/-- **Theorem 2.1 for the ground state** with `m` up and `m` down electrons: `r` is the smallest of the two numbers of sites and `m`. -/
theorem hubbard_groups_ground (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ Fintype.card Λ) (hρ : Tendsto (fun T : ℝ => gsN T m A U J) atTop (𝓝 ρ)) (f g : Λ → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (r : ℕ) (hr : r = min (min (univ.filter fun x => f x ≠ 0).card (univ.filter fun x => g x ≠ 0).card) m)
    (hr0 : 0 < r) (k : ℕ) : (avg ρ ((∑ x, (g x : ℂ) • b x)ᴴ ^ k * (∑ x, (f x : ℂ) • b x) ^ k)).re
      ≤ k ! * (∏ j ∈ range k, (1 - (j : ℝ) / r)) * (avg ρ ((∑ x, (g x : ℂ) • b x)ᴴ * ∑ x, (f x : ℂ) • b x)).re ^ k := by
  rw [← An_eq, ← An_eq, An_star]
  refine groups_gen (ground_pairState h m hm' ρ hρ) f g hf hg r hr0 (by omega) (fun k hk => ?_) k
  by_cases h1 : (univ.filter fun x => f x ≠ 0).card < k
  · rw [An_pow_zero f _ (fun x hx => by simpa using hx) k h1, mul_zero, avg_zero]
  by_cases h2 : (univ.filter fun x => g x ≠ 0).card < k
  · rw [Cr_pow_zero g _ (fun x hx => by simpa using hx) k h2, zero_mul, avg_zero]
  · exact ground_vanish h m hm' ρ hρ f _ k (by omega)

/-- **Theorem 2.1, zeros**: all zeros of the polynomial `∑_k m_k s^k / (k!)²`, `m_k = ⟨(Q*)^k P^k⟩`, are real and negative (`m_k = 0` for `k > |Λ|`). -/
theorem hubbard_groups_zeros (f g : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (s : ℂ)
    (hs : ∑ k ∈ range (Fintype.card Λ + 2), avg ρ ((∑ x, (g x : ℂ) • b x)ᴴ ^ k * (∑ x, (f x : ℂ) • b x) ^ k) * s ^ k / ((k ! : ℂ) ^ 2) = 0) :
    s.im = 0 ∧ s.re < 0 := by
  rw [← An_eq, ← An_eq, An_star] at hs
  exact groups_zeros (IsState.pairState h hρ) f g hf hg s hs

/-- **Theorem 2.2**, products of annihilation operators: for `O_X = ∏ c_{X↑_i ↑} ∏ c_{X↓_i ↓}` with `p` up and `q` down electrons and `O_Y` likewise,
`|⟨O_Y* O_X⟩|² ≤ (p^p/p!) per G(Y↑,X↑) · (q^q/q!) per G(Y↓,X↓)`, where `per G(Y,X) = ∑_σ ∏_i G(Y_i, X_{σ(i)})`. -/
theorem hubbard_products {p q : ℕ} (Yu Xu : Fin p → Λ) (Yd Xd : Fin q → Λ) (h₁ : Function.Injective Yu) (h₂ : Function.Injective Xu)
    (h₃ : Function.Injective Yd) (h₄ : Function.Injective Xd) :
    ‖avg ρ ((((List.ofFn Yu).map fun x => cE x .up).prod * ((List.ofFn Yd).map fun x => cE x .dn).prod)ᴴ
        * (((List.ofFn Xu).map fun x => cE x .up).prod * ((List.ofFn Xd).map fun x => cE x .dn).prod))‖ ^ 2
      ≤ ((p : ℝ) ^ p / p ! * perG ρ Yu Xu) * ((q : ℝ) ^ q / q ! * perG ρ Yd Xd) :=
  pure_products (IsState.pairState h hρ) Yu Xu Yd Xd h₁ h₂ h₃ h₄

/-- **Theorem 2.2**, on-site pairs: `⟨∏ b*_{Y_i} ∏ b_{X_i}⟩ ≤ (p^p/p!) per G(Y,X)`. -/
theorem hubbard_pairs {p : ℕ} (Y X : Fin p → Λ) (hY : Function.Injective Y) (hX : Function.Injective X) :
    (avg ρ (((List.ofFn Y).map fun y => (b y)ᴴ).prod * ((List.ofFn X).map b).prod)).re ≤ (p : ℝ) ^ p / p ! * perG ρ Y X :=
  pairs_perm (IsState.pairState h hρ) Y X hY hX

/-- **Theorem 2.3**, every local operator: `O₁, O₂` are operators of two disjoint regions with at most `r` sites and remove `p` up and `q` down electrons
(`p, q` may be negative).  If `⟨b*_y b_x⟩ ≤ ε` for `x` in the first and `y` in the second region, then `|⟨O₂* O₁⟩| ≤ C(r) ‖O₁‖ ‖O₂‖ ε^((|p| + |q|)/2)`,
with an explicit number `C(r)` that depends on `r` only. -/
theorem hubbard_local_operators (r : ℕ) (R₁ R₂ : Finset Λ) (hR : Disjoint R₁ R₂) (r₁ : R₁.card ≤ r) (r₂ : R₂.card ≤ r) (p q : ℤ)
    (O₁ O₂ : Matrix (Conf Λ) (Conf Λ) ℂ) (h₁ : O₁ ∈ LocalAlg R₁) (h₂ : O₂ ∈ LocalAlg R₂) (t₁ : HasType O₁ p q) (t₂ : HasType O₂ p q)
    (ε : ℝ) (hε : 0 ≤ ε) (hG : ∀ x ∈ R₁, ∀ y ∈ R₂, G ρ y x ≤ ε) :
    ‖avg ρ (O₂ᴴ * O₁)‖ ≤ Cst r * ‖O₁‖ * ‖O₂‖ * Real.sqrt ε ^ (p.natAbs + q.natAbs) :=
  local_operators (IsState.pairState h hρ) r R₁ R₂ hR r₁ r₂ p q O₁ O₂ h₁ h₂ t₁ t₂ ε hε hG

/-- **Theorem 2.3**, products `O_i = ∏_{Wu_i} c*_↑ ∏_{Xu_i} c_↑ ∏_{Wd_i} c*_↓ ∏_{Xd_i} c_↓` in two disjoint regions, with explicit constants: with `K↑ = |Wu₂| + |Xu₁|`,
`K↓ = |Wd₂| + |Xd₁|`, `|p| = ||Xu₁| - |Wu₁||`, `|q| = ||Xd₁| - |Wd₁||` one has `|⟨O₂* O₁⟩|² ≤ K↑^K↑ K↓^K↓ ε^(|p| + |q|)`. -/
theorem hubbard_monomials (Wu₂ Xu₂ Wd₂ Xd₂ Wu₁ Xu₁ Wd₁ Xd₁ : List Λ) (a₁ : Wu₁.Nodup) (a₂ : Xu₁.Nodup) (a₃ : Wd₁.Nodup) (a₄ : Xd₁.Nodup)
    (b₁ : Wu₂.Nodup) (b₂ : Xu₂.Nodup) (b₃ : Wd₂.Nodup) (b₄ : Xd₂.Nodup) (R₁ R₂ : Finset Λ) (hR : Disjoint R₁ R₂)
    (hR₁ : ∀ x, x ∈ Wu₁ ∨ x ∈ Xu₁ ∨ x ∈ Wd₁ ∨ x ∈ Xd₁ → x ∈ R₁) (hR₂ : ∀ x, x ∈ Wu₂ ∨ x ∈ Xu₂ ∨ x ∈ Wd₂ ∨ x ∈ Xd₂ → x ∈ R₂)
    (pu : Xu₂.length + Wu₁.length = Wu₂.length + Xu₁.length) (pd : Xd₂.length + Wd₁.length = Wd₂.length + Xd₁.length)
    (ε : ℝ) (hε : 0 ≤ ε) (hG : ∀ x ∈ R₁, ∀ y ∈ R₂, G ρ y x ≤ ε) :
    ‖avg ρ ((mon Wu₂ Xu₂ Wd₂ Xd₂)ᴴ * mon Wu₁ Xu₁ Wd₁ Xd₁)‖ ^ 2
      ≤ (((Wu₂.length + Xu₁.length : ℕ) : ℝ) ^ (Wu₂.length + Xu₁.length) * ε ^ ((Xu₁.length - Wu₁.length) + (Wu₁.length - Xu₁.length)))
        * (((Wd₂.length + Xd₁.length : ℕ) : ℝ) ^ (Wd₂.length + Xd₁.length) * ε ^ ((Xd₁.length - Wd₁.length) + (Wd₁.length - Xd₁.length))) :=
  monomials (IsState.pairState h hρ) Wu₂ Xu₂ Wd₂ Xd₂ Wu₁ Xu₁ Wd₁ Xd₁ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ R₁ R₂ hR hR₁ hR₂ pu pd ε hε hG

/-- **Corollary 2.4** for a finite system with `V = |Λ|` sites: `O_x` is an operator of norm at most one on a region with at most `r` sites, no site belongs to more than `r` of the
regions, all `O_x` remove `p` up and `q` down electrons.  Then `∑_{x,y} |⟨O_y* O_x⟩|` is at most `C(r) r V (∑ G)^(1/2) + r² V` if `|p| + |q| ≥ 1`, and at most
`C(r) r² ∑ G + r² V` if `|p| + |q| ≥ 2`; divided by `V²` these are the bounds of the paper. -/
theorem hubbard_order_finite (r : ℕ) (p q : ℤ) (Reg : Λ → Finset Λ) (hr : ∀ x, (Reg x).card ≤ r) (hr' : ∀ z, (univ.filter fun x => z ∈ Reg x).card ≤ r)
    (O : Λ → Matrix (Conf Λ) (Conf Λ) ℂ) (hO : ∀ x, O x ∈ LocalAlg (Reg x)) (hT : ∀ x, HasType (O x) p q) (hn : ∀ x, ‖O x‖ ≤ 1) :
    (1 ≤ p.natAbs + q.natAbs → ∑ x, ∑ y, ‖avg ρ ((O y)ᴴ * O x)‖
      ≤ Cst r * r * Fintype.card Λ * Real.sqrt (∑ x, ∑ y, G ρ y x) + r ^ 2 * Fintype.card Λ) ∧
    (2 ≤ p.natAbs + q.natAbs → ∑ x, ∑ y, ‖avg ρ ((O y)ᴴ * O x)‖ ≤ Cst r * r ^ 2 * (∑ x, ∑ y, G ρ y x) + r ^ 2 * Fintype.card Λ) :=
  order_finite (IsState.pairState h hρ) r p q Reg hr hr' O hO hT hn

/-- **Equation (2.2)**, pairs with a form factor: `∑_{x,y} |⟨O_y* O_x⟩| ≤ (∑_δ |shape(δ)|)² ∑_{x,y} G(y,x)` for `O_x = ∑_δ shape(δ) c_{s_δ(x)↓} c_{x↑}`, `s_δ` injective. -/
theorem hubbard_form_factor (ι : Type) [Fintype ι] (shape : ι → ℂ) (s : ι → Λ → Λ) (hs : ∀ i, Function.Injective (s i)) :
    ∑ x, ∑ y, ‖avg ρ ((∑ i, shape i • (cE (s i y) .dn * cE y .up))ᴴ * ∑ i, shape i • (cE (s i x) .dn * cE x .up))‖
      ≤ (∑ i, ‖shape i‖) ^ 2 * ∑ x, ∑ y, G ρ y x :=
  form_factor (IsState.pairState h hρ) ι shape s hs

/-- **Corollary 2.5**, decay: if `G(y,x) ≤ a e^{-d(x,y)/ξ}`, then the correlation of operators that remove `p` up and `q` down electrons, on regions with distance at least `D`, is at most a
constant times `e^{-((|p|+|q|)/2) D/ξ}`. -/
theorem hubbard_decay (d : Λ → Λ → ℝ) (a ξ : ℝ) (ha : 0 ≤ a) (hξ : 0 < ξ) (hG : ∀ x y, G ρ y x ≤ a * Real.exp (-(d x y / ξ))) (r : ℕ) (R₁ R₂ : Finset Λ)
    (hR : Disjoint R₁ R₂) (r₁ : R₁.card ≤ r) (r₂ : R₂.card ≤ r) (D : ℝ) (hD : ∀ x ∈ R₁, ∀ y ∈ R₂, D ≤ d x y) (p q : ℤ) (O₁ O₂ : Matrix (Conf Λ) (Conf Λ) ℂ)
    (h₁ : O₁ ∈ LocalAlg R₁) (h₂ : O₂ ∈ LocalAlg R₂) (t₁ : HasType O₁ p q) (t₂ : HasType O₂ p q) :
    ‖avg ρ (O₂ᴴ * O₁)‖ ≤ Cst r * ‖O₁‖ * ‖O₂‖ * (Real.sqrt a ^ (p.natAbs + q.natAbs) * Real.exp (-(((p.natAbs + q.natAbs : ℕ) : ℝ) / 2 * (D / ξ)))) :=
  decay (IsState.pairState h hρ) d a ξ ha hξ hG r R₁ R₂ hR r₁ r₂ D hD p q O₁ O₂ h₁ h₂ t₁ t₂

end

/-! ### No order -/

section
variable (Λ : ℕ → Type) [∀ n, LinearOrder (Λ n)] [∀ n, Fintype (Λ n)] (A : ∀ n, Matrix (Λ n) (Λ n) ℂ) (U : ∀ n, Λ n → ℝ) (J : ∀ n, Λ n → Λ n → ℝ)
    (h : ∀ n, Attractive (A n) (U n) (J n)) (ρ : ∀ n, Matrix (Conf (Λ n)) (Conf (Λ n)) ℂ) (hρ : ∀ n, IsState (A n) (U n) (J n) (ρ n))
    (hV : Tendsto (fun n => Fintype.card (Λ n)) atTop atTop)
    (hpair : Tendsto (fun n => (∑ x, ∑ y, G (ρ n) y x) / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0))
include h hρ hV hpair

/-- **No charged order without order of on-site pairs** (Corollary 2.4 of the paper).  Consider attractive Hubbard models on finite sets `Λ_n` of sites, `|Λ_n| → ∞`, with any
Hermitian hopping matrices (chemical potential and disorder included), attractions `U ≥ 0` and pair hopping `J ≥ 0`, in equilibrium at any temperatures or in ground states with fixed
equal numbers of up and down electrons.  For every site `x` let `O_x` be an operator of norm at most one on a region with at most `r` sites, such that no site
belongs to more than `r` of the regions, and let all `O_x` remove `p` up and `q` down electrons, `(p, q) ≠ (0, 0)`.  If the on-site pairs do not order,
`|Λ|⁻² ∑_{x,y} ⟨b*_y b_x⟩ → 0`, then the operators `O_x` do not order: `|Λ|⁻² ∑_{x,y} |⟨O_y* O_x⟩| → 0`. -/
theorem no_charged_order (r : ℕ) (p q : ℤ) (hpq : (p, q) ≠ (0, 0)) (Reg : ∀ n, Λ n → Finset (Λ n))
    (hr : ∀ n x, (Reg n x).card ≤ r) (hr' : ∀ n z, (univ.filter fun x => z ∈ Reg n x).card ≤ r)
    (O : ∀ n, Λ n → Matrix (Conf (Λ n)) (Conf (Λ n)) ℂ) (hO : ∀ n x, O n x ∈ LocalAlg (Reg n x)) (hT : ∀ n x, HasType (O n x) p q) (hn : ∀ n x, ‖O n x‖ ≤ 1) :
    Tendsto (fun n => (∑ x, ∑ y, ‖avg (ρ n) ((O n y)ᴴ * O n x)‖) / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0) :=
  no_order_general Λ ρ (fun n => IsState.pairState (h n) (hρ n)) hV r p q hpq Reg hr hr' O hO hT hn hpair

/-- **No charge-`4e` order**: the quartets `b_x b_{s(x)}` on a site and its neighbour `s(x)` (`s` injective, for example a translation). -/
theorem no_quartet_order (s : ∀ n, Λ n → Λ n) (hs : ∀ n, Function.Injective (s n)) :
    Tendsto (fun n => (∑ x, ∑ y, ‖avg (ρ n) ((b y * b (s n y))ᴴ * (b x * b (s n x)))‖) / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0) :=
  quartet_order_general Λ ρ (fun n => IsState.pairState (h n) (hρ n)) hV hpair s hs

/-- **No triplet order** of pairs of two up electrons, `c_{s(x)↑} c_{x↑}`. -/
theorem no_triplet_order (s : ∀ n, Λ n → Λ n) (hs : ∀ n, Function.Injective (s n)) :
    Tendsto (fun n => (∑ x, ∑ y, ‖avg (ρ n) ((cE (s n y) .up * cE y .up)ᴴ * (cE (s n x) .up * cE x .up))‖) / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0) :=
  triplet_order_general Λ ρ (fun n => IsState.pairState (h n) (hρ n)) hV hpair s hs

/-- **No order of pairs of an up and a down electron with any shape**, `∑ |shape| ≤ 1`: `∑_δ shape(δ) c_{x+δ,↓} c_{x↑}`; `x + δ` stands for `s δ x`.  With
`shape = (1/4, 1/4, -1/4, -1/4)` on the four neighbours of the square lattice this is the `d`-wave pair. -/
theorem no_shaped_pair_order (ι : Type) [Fintype ι] (shape : ι → ℂ) (hφ : ∑ i, ‖shape i‖ ≤ 1) (s : ∀ n, ι → Λ n → Λ n) (hs : ∀ n i, Function.Injective (s n i)) :
    Tendsto (fun n => (∑ x, ∑ y, ‖avg (ρ n) ((∑ i, shape i • (cE (s n i y) .dn * cE y .up))ᴴ * ∑ i, shape i • (cE (s n i x) .dn * cE x .up))‖)
      / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0) :=
  shaped_pair_order_general Λ ρ (fun n => IsState.pairState (h n) (hρ n)) hV hpair ι shape hφ s hs

end

end NoChargedOrder
