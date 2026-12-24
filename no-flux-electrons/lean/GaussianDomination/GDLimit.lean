import GDTrace

/-!
# passage to the limit

For every pair of planes the time slicing may be different (the order of the factors in a slice has to be mirror
symmetric for that pair).  Only the limits have to agree.  The reflection inequality passes to the limit, and the
maximum argument is applied to the limit.
-/

open Finset Filter Topology

namespace GD
variable {B P : Type*} [Fintype B] [DecidableEq B]

/-- **Gaussian domination for limits of mirror forms**, sharp form with `⟨D_b⟩`. -/
theorem gaussian_domination_limit_sharp {Z : ℝ} (hZ : 0 < Z) {G : B → B → ℝ} {c d : B → ℝ}
    (R : P → Reflection B) (hcov : ∀ b, ∃ p, (R p).side b = 0)
    {Zn : P → ℕ → ℝ} {Gn : P → ℕ → B → B → ℝ} {cn dn : P → ℕ → B → ℝ}
    (M : ∀ p N, MirrorForm B (Zn p N) (Gn p N) (cn p N) (dn p N)) (hR : ∀ p N, (M p N).R = R p)
    (hGn : ∀ p N b b', Gn p N b b' = Gn p N b' b)
    (limZ : ∀ p, Tendsto (Zn p) atTop (𝓝 Z))
    (limG : ∀ p b b', Tendsto (fun N => Gn p N b b') atTop (𝓝 (G b b')))
    (limc : ∀ p b, Tendsto (fun N => cn p N b) atTop (𝓝 (c b)))
    (limd : ∀ p b, Tendsto (fun N => dn p N b) atTop (𝓝 (d b))) (h : B → ℝ) :
    ∑ b, ∑ b', h b * h b' * G b b' ≤ ∑ b, h b ^ 2 * (c b - d b) := by
  have lim : ∀ p (g : B → ℝ), Tendsto (fun N => qf (Gn p N) (cn p N) (dn p N) g) atTop
      (𝓝 (qf G c d g)) := by
    intro p g
    unfold qf gf
    exact (tendsto_finset_sum _ fun b _ => tendsto_finset_sum _ fun b' _ =>
      (limG p b b').const_mul _).sub
      (tendsto_finset_sum _ fun b _ => ((limc p b).sub (limd p b)).const_mul _)
  have h1 : qf G c d h ≤ 0 := by
    refine max_argument_of_continuous (qf G c d) ?_ ?_ (fun p => (R p).cross) (fun p => (R p).hl)
      (fun p => (R p).hr) (fun p => (R p).norm_identity) ?_
      (fun b => (hcov b).imp fun p hp => by simp [Reflection.cross, hp]) h
    · unfold qf gf; fun_prop
    · intro t h
      unfold qf gf
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]
      congr 1
      · exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring
      · exact sum_congr rfl fun b _ => by ring
    · intro p g
      refine le_of_tendsto_of_tendsto (lim p g) (((lim p _).add (lim p _)).div_const 2) ?_
      filter_upwards [(limZ p).eventually (lt_mem_nhds hZ)] with N hN
      have := (M p N).reflection_ineq hN (hGn p N) g
      rwa [hR p N] at this
  unfold qf gf at h1
  linarith

/-- **Gaussian domination for limits of mirror forms.** -/
theorem gaussian_domination_limit {Z : ℝ} (hZ : 0 < Z) {G : B → B → ℝ} {c d : B → ℝ}
    (R : P → Reflection B) (hcov : ∀ b, ∃ p, (R p).side b = 0)
    {Zn : P → ℕ → ℝ} {Gn : P → ℕ → B → B → ℝ} {cn dn : P → ℕ → B → ℝ}
    (M : ∀ p N, MirrorForm B (Zn p N) (Gn p N) (cn p N) (dn p N)) (hR : ∀ p N, (M p N).R = R p)
    (hGn : ∀ p N b b', Gn p N b b' = Gn p N b' b)
    (limZ : ∀ p, Tendsto (Zn p) atTop (𝓝 Z))
    (limG : ∀ p b b', Tendsto (fun N => Gn p N b b') atTop (𝓝 (G b b')))
    (limc : ∀ p b, Tendsto (fun N => cn p N b) atTop (𝓝 (c b)))
    (limd : ∀ p b, Tendsto (fun N => dn p N b) atTop (𝓝 (d b))) (h : B → ℝ) :
    ∑ b, ∑ b', h b * h b' * G b b' ≤ ∑ b, h b ^ 2 * c b := by
  refine (gaussian_domination_limit_sharp hZ R hcov M hR hGn limZ limG limc limd h).trans
    (sum_le_sum fun b _ => ?_)
  obtain ⟨p, hp⟩ := hcov b
  have : 0 ≤ d b := ge_of_tendsto' (limd p b) fun N => (M p N).d_nonneg b (by rw [hR]; exact hp)
  nlinarith [sq_nonneg (h b)]

/-- The same with the hypotheses in terms of traces of time-ordered products. -/
theorem gaussian_domination_limit_traces {Z : ℝ} (hZ : 0 < Z) {G : B → B → ℝ} {c d : B → ℝ}
    (R : P → Reflection B) (hcov : ∀ b, ∃ p, (R p).side b = 0)
    {Zn : P → ℕ → ℝ} {Gn : P → ℕ → B → B → ℝ} {cn dn : P → ℕ → B → ℝ} (hZn : ∀ p N, 0 < Zn p N)
    (M : ∀ p N, TraceMirror B (Zn p N) (Gn p N) (cn p N) (dn p N)) (hR : ∀ p N, (M p N).R = R p)
    (hGn : ∀ p N b b', Gn p N b b' = Gn p N b' b)
    (limZ : ∀ p, Tendsto (Zn p) atTop (𝓝 Z))
    (limG : ∀ p b b', Tendsto (fun N => Gn p N b b') atTop (𝓝 (G b b')))
    (limc : ∀ p b, Tendsto (fun N => cn p N b) atTop (𝓝 (c b)))
    (limd : ∀ p b, Tendsto (fun N => dn p N b) atTop (𝓝 (d b))) (h : B → ℝ) :
    ∑ b, ∑ b', h b * h b' * G b b' ≤ ∑ b, h b ^ 2 * c b :=
  gaussian_domination_limit hZ R hcov (fun p N => (M p N).toMirrorForm (hZn p N)) hR hGn limZ limG
    limc limd h

end GD
