import PairOrder.Boxes

/-!
# The statement: long-range pair order of the Gutzwiller-projected pair states at every doping

All definitions used, in plain words.

* `Torus d m`: the sites, `d ≥ 1` directions, every side has `2 ^ m` sites, closed to a torus. `V = 2 ^ (d m)` sites.
* `torusPair γ m x y`: the pair function. It is `γ i` when `y` is one of the two neighbours of `x` in direction `i`, and
  zero when `x`, `y` are not neighbours; so it is symmetric (singlets). Every `γ i` is any complex number of absolute value
  one: `d = 2` with `γ = (1, 1)` is the s-wave state, `(1, -1)` the d-wave state, `(1, i)` the s + i d state.
* `Electrons c vac`: `c (x, true)` and `c (x, false)` annihilate an up and a down electron on the site `x`; all canonical
  anticommutation relations hold, `c i vac = 0`, and `vac` has norm one. The space `H` is any complex Hilbert space of
  finite dimension. `electrons_fock` shows that such operators exist on every finite set of sites.
* `gutz c`: the orthogonal projection onto all vectors on which `n (x, up) n (x, down) = 0` for every site `x`.
* `creator c g = P (1/√2) ∑ x y, g x y c⁺(x, up) c⁺(y, down) P`, the projected creator of one pair.
* `pairState T vac k = T ^ k vac / k!`. By `Electrons.pairState_creator` this is `P` applied to the part with `k` pairs of
  `exp ((1/√2) ∑ x y, g x y c⁺(x, up) c⁺(y, down)) vac`, the projected BCS state. It is not normalised.
* `mean A ψ = ⟨ψ, A ψ⟩ / ⟨ψ, ψ⟩`. With `T = creator c g` the operator `T * star T` is `B⁺ B`, so its mean counts the pairs of
  electrons that can be moved as a pair from anywhere to anywhere.
* Doping `δ`: `0 < δ < 1`; the number of pairs is `(1 - δ) V / 2` rounded down, so `2 k` electrons on `V` sites.
* `orderConst A B x = x ^ 2 exp (-(4 (A + B) / min x (1/2 - x) + 1)) / 8`, explicit and positive.

There is no further premise. The size `m₀` from which on the bound holds is not explicit. The statement is about states; it
does not say which Hamiltonian has them as ground states.
-/

namespace PairOrder

/-- The lower bound of `⟨B⁺ B⟩ / V ^ 2` at doping `δ` in `d` directions. -/
noncomputable def order (d : ℕ) (δ : ℝ) : ℝ := orderConst (Real.log 2 / 2) (2 * √2 * d) ((1 - δ) / 2)

/-- **Long-range pair order at every doping.** -/
def OrderAtEveryDoping.{u} : Prop :=
  ∀ (d : ℕ) [NeZero d] (γ : Fin d → ℂ), (∀ i, ‖γ i‖ = 1) → ∀ δ : ℝ, 0 < δ → δ < 1 →
    0 < order d δ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
        (c : Torus d m × Bool → H →L[ℂ] H) (vac : H), Electrons c vac →
        let V : ℝ := Fintype.card (Torus d m)
        let T := creator c (torusPair γ m)
        let ψ := pairState T vac ⌊(1 - δ) * V / 2⌋₊
        ψ ≠ 0 ∧ order d δ * V ^ 2 ≤ mean (T * star T) ψ

end PairOrder
