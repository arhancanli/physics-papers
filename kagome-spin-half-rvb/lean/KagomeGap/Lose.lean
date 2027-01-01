import KagomeGap.JoinRaw
import KagomeGap.RawEnd2

/-! **The third clause of `Local` for the functionals of the text**: `lose_fun`. For any vector `v` on the labels of the lost window `X` the functional is one of the state
`z.lose w`, EXACTLY (no constant left), for `e₀` open and cut with the same vectors. Paper:  -/

namespace KagomeGap.Kagome
open Finset
section
variable {C T : Finset Tri} {M M' W W' S : Finset Site} {r : ℝ} {ι : Type*} [Fintype ι]

/-- only the steps of `C` count -/
theorem Zr_congr {o o' : ι → Label} (hM : ∀ s ∈ sites C, s ∈ M ↔ s ∈ M') (hW : ∀ s ∈ sites C, s ∈ W ↔ s ∈ W') (ho : ∀ i, ∀ s ∈ sites C, s ∈ W → o i s = o' i s) (x : ι → ℂ) :
    Zr r C M W o x = Zr r C M' W' o' x := by
  have u : ∀ s ∈ sites C, s ∈ M ∪ W ↔ s ∈ M' ∪ W' := fun s hs => by rw [mem_union, mem_union, hM s hs, hW s hs]
  have a1 : ∀ i (q : Ends C → Bool), mq W (o i) q = mq W' (o' i) q := fun i q => funext fun e => by
    unfold mq
    by_cases k : e.1.1 ∈ W
    · rw [if_pos k, if_pos ((hW _ e.1.2).1 k), ho i _ e.1.2 k]
    · rw [if_neg k, if_neg fun q => k ((hW _ e.1.2).2 q)]
  have a2 : ∀ i (q : Ends C → Fin 2), ms W (o i) q = ms W' (o' i) q := fun i q => funext fun e => by
    unfold ms
    by_cases k : e.1.1 ∈ W
    · rw [if_pos k, if_pos ((hW _ e.1.2).1 k), ho i _ e.1.2 k]
    · rw [if_neg k, if_neg fun q => k ((hW _ e.1.2).2 q)]
  unfold Zr
  refine sum_congr rfl fun q _ => sum_congr rfl fun σ _ => ?_
  have t : Tied (M ∪ W) q σ ↔ Tied (M' ∪ W') q σ := by
    unfold Tied; exact forall_congr' fun s => by rw [u s.1 s.2]
  have V : ∀ i, VM C (M ∪ W) (fun _ => none) (eL true (mq W (o i) q)) (eL 0 (ms W (o i) σ)) = VM C (M' ∪ W') (fun _ => none) (eL true (mq W' (o' i) q)) (eL 0 (ms W' (o' i) σ)) := fun i => by
    rw [a1, a2]; exact VM_ext u (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  rw [if_congr t rfl rfl]; simp only [V]

/-- any family of labels can be collected to one vector on the labels of `C` -/
theorem Zr_fiber {o : ι → Label} (x : ι → ℂ) (ν : ι → All C) (hν : ∀ i, ∀ s ∈ sites C, s ∈ W → o i s = ex (ν i) s) :
    Zr r C M W o x = Zr r C M W (fun μ : All C => ex μ) fun μ => ∑ i, if ν i = μ then x i else 0 := by
  rw [Zr_congr (o' := fun i => ex (ν i)) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) hν]
  have c : ∀ f : All C → ℂ, ∑ i, x i * f (ν i) = ∑ μ, (∑ i, if ν i = μ then x i else 0) * f μ := fun f => by
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq univ, if_pos (mem_univ _)]
  unfold Zr
  refine sum_congr rfl fun q _ => sum_congr rfl fun σ _ => ?_
  rw [c fun μ => (VM C (M ∪ W) (fun _ => none) (eL true (mq W (ex μ) q)) (eL 0 (ms W (ex μ) σ)) : ℂ)]

theorem Zr_smul (o : ι → Label) (x : ι → ℂ) (k : ℂ) : Zr r C M W o (fun i => k * x i) = ‖k‖ ^ 2 * Zr r C M W o x := by
  unfold Zr
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · simp only [mul_assoc, ← mul_sum, norm_mul]; ring
  · rw [mul_zero]

theorem lose_form (h : Disjoint C T) (hr : 0 < r) (M W : Finset Site) (hS : S = sh C T \ (M ∪ W)) (hO : ∀ s ∈ legs C, s ∈ M ∪ (W ∪ S)) (hL : ∀ s ∈ sites C, s ∈ W ∪ S → s ∈ legs C)
    (o : ι → Label) (x : ι → ℂ) (v : All T → ℂ) : ∃ x' : All C → ℂ, ∀ N : Finset Site, (∀ s ∈ N, ∀ b, nb s b ∈ C) →
      ∑ c, ∑ c', (if DR C T (M ∪ W ∪ N) W c c' then wO r (C ∪ T) T (M ∪ W ∪ N) c else 0) * ‖∑ μ, v μ * yr C T (M ∪ W ∪ N) W o x c c' μ‖ ^ 2 =
        Zr r C (M ∪ N) (W ∪ S) (fun μ : All C => ex μ) x' := by
  obtain ⟨K, K0, H⟩ := end_raw h hr M W hS hO o x v
  refine ⟨fun μ => (Real.sqrt K : ℂ) * ∑ i, if (fun s : ↥(legs C) => oE S o i s.1) = μ then xE T S x v i else 0, fun N hN => ?_⟩
  rw [H N hN, Zr_smul, Zr_fiber (xE T S x v) (fun i => fun s : ↥(legs C) => oE S o i s.1) fun i s hs k => (show ex (fun s : ↥(legs C) => oE S o i s.1) s = oE S o i s from put_in (hL s hs k)).symm]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg K), Real.sq_sqrt K0]
end
end KagomeGap.Kagome

namespace KagomeGap.Join
open KagomeFront Finset

/-- **after a loss the functional belongs to the state `z.lose w`**, for every vector `v` on the labels of the lost window -/
theorem lose_fun {t : Fin 3} {z : Cell} {w : Try} (F : Fun t z) {X : Finset Kagome.Tri} (hX : ∀ T, T ∈ X ↔ ofT T ∈ z.win w) {r : ℝ} (hr : 0 < r) (v : Kagome.All X → ℂ) :
    ∃ G : Fun t (z.lose w), G.B = F.B \ X ∧ ∀ N : Finset Kagome.Site, (∀ s ∈ N, ∀ b, Kagome.nb s b ∈ F.B \ X) →
      ∑ k, ∑ c, ∑ c', (if Kagome.DR (F.B \ X) X (F.M ∪ F.W ∪ N) F.W c c' then Kagome.wO r (F.B \ X ∪ X) X (F.M ∪ F.W ∪ N) c else 0) *
        ‖∑ μ, v μ * Kagome.yr (F.B \ X) X (F.M ∪ F.W ∪ N) F.W (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k) c c' μ‖ ^ 2 = G.raw r (G.M ∪ N) := by
  obtain ⟨C, hC⟩ : ∃ C, C = F.B \ X := ⟨_, rfl⟩
  rw [← hC]
  obtain ⟨S, hS⟩ : ∃ S, S = Kagome.sh C X \ (F.M ∪ F.W) := ⟨_, rfl⟩
  have d : Disjoint C X := by rw [hC]; exact sdiff_disjoint
  have CB : C ⊆ F.B := by rw [hC]; exact sdiff_subset
  have mC : ∀ {T}, T ∈ C ↔ T ∈ F.B ∧ T ∉ X := fun {T} => by rw [hC]; exact mem_sdiff
  have hO : ∀ s ∈ Kagome.legs C, s ∈ F.M ∪ (F.W ∪ S) := fun s hs => by
    have sC := (mem_filter.1 hs).1
    by_cases m : s ∈ F.M
    · exact mem_union_left _ m
    refine mem_union_right _ ?_
    by_cases l : s ∈ Kagome.legs F.B
    · exact mem_union_left _ (mem_sdiff.2 ⟨l, m⟩)
    refine mem_union_right _ ?_
    have sX : s ∈ Kagome.sites X := by
      by_contra n
      refine Kagome.not_leg (fun b => ?_) hs
      by_contra k
      have kB : Kagome.nb s b ∈ F.B := by
        by_contra q
        exact l (Kagome.leg_out (Kagome.sites_mono CB sC) q)
      exact k (mC.2 ⟨kB, fun q => n (Kagome.in_sites q)⟩)
    rw [hS]
    exact mem_sdiff.2 ⟨mem_inter.2 ⟨sC, sX⟩, fun q => (mem_union.1 q).elim m fun q => l (mem_sdiff.1 q).1⟩
  have hL : ∀ s ∈ Kagome.sites C, s ∈ F.W ∪ S → s ∈ Kagome.legs C := fun s sC k => by
    rcases mem_union.1 k with k | k
    · by_contra n
      refine Kagome.not_leg (fun b => ?_) (mem_sdiff.1 k).1
      by_contra q
      exact n (Kagome.leg_out sC fun p => q (CB p))
    · rw [hS] at k
      exact mem_filter.2 ⟨sC, (Kagome.deg_sh d (mem_sdiff.1 k).1).1⟩
  choose x' hx' using fun k => Kagome.lose_form (S := S) d hr F.M F.W hS hO hL (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k) v
  have hBC : ∀ s, s ∈ C ↔ ofT s ∉ (z.lose w).U := fun s => by rw [mC, F.hB, hX]; exact not_or.symm
  obtain ⟨M', hM'⟩ : ∃ M', M' = F.M.filter fun s => s ∈ Kagome.sites C := ⟨_, rfl⟩
  have mM : ∀ {s}, s ∈ M' ↔ s ∈ F.M ∧ s ∈ Kagome.sites C := fun {s} => by rw [hM']; exact mem_filter
  have hMC : ∀ s, s ∈ M' ↔ s ∈ Kagome.sites C ∧ (ofS s ∈ (z.lose w).M ∨ ofS s ∈ behind t) := fun s => by
    rw [mM, F.hM]
    constructor
    · rintro ⟨⟨-, q⟩, sC⟩
      refine ⟨sC, q.imp (fun q => ⟨q, ?_⟩) id⟩
      obtain ⟨b, hb⟩ : ∃ b, Kagome.nb s b ∈ C := (Kagome.mem_sites'.1 sC).elim (fun k => ⟨_, k⟩) fun k => ⟨_, k⟩
      exact ⟨_, nb_sides s b, fun k => (mC.1 hb).2 ((hX _).2 k)⟩
    · rintro ⟨sC, q⟩
      exact ⟨⟨Kagome.sites_mono CB sC, q.imp (fun q => q.1) id⟩, sC⟩
  refine ⟨⟨C, hBC, M', hMC, F.n, x'⟩, rfl, fun N hN => ?_⟩
  change _ = ∑ k, Kagome.Zr r C (M' ∪ N) (Kagome.legs C \ M') (fun μ : Kagome.All C => Kagome.ex μ) (x' k)
  refine sum_congr rfl fun k _ => ?_
  rw [hx' k N hN]
  refine Kagome.Zr_congr (fun s hs => ?_) (fun s hs => ?_) (fun _ _ _ _ => rfl) _
  · rw [mem_union, mem_union, mM]; exact or_congr_left ⟨fun q => ⟨q, hs⟩, fun q => q.1⟩
  · constructor
    · intro q
      refine mem_sdiff.2 ⟨hL s hs q, fun p => ?_⟩
      have p' := (mM.1 p).1
      rcases mem_union.1 q with q | q
      · exact (mem_sdiff.1 q).2 p'
      · rw [hS] at q; exact (mem_sdiff.1 q).2 (mem_union_left _ p')
    · intro q
      obtain ⟨q1, q2⟩ := mem_sdiff.1 q
      exact (mem_union.1 (hO s q1)).resolve_left fun p => q2 (mM.2 ⟨p, hs⟩)
#print axioms lose_fun
end KagomeGap.Join
