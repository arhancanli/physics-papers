import KagomeGap.StartSym
/-! **The region**. `Z` of the board `C ∪ T` with the labels at its legs is a sum of raw functionals of `C`, when no leg of the board meets `C`; the same vectors with `e` open and cut.
The window of Lemma 3.1 (`loc`) is here the OUTSIDE `T` of the region. `loc_ex`: the equation inside the proof of `loc` (Loc.lean), as a theorem. -/
namespace KagomeGap.Kagome
open Finset
section
variable {C T : Finset Tri} {M₀ N : Finset Site} {ι : Type*} [Fintype ι] {r : ℝ}
theorem loc_exN (h : Disjoint C T) (hN : ∀ s ∈ N, ∀ b, nb s b ∈ T) (L : ι → Label) (hL : ∀ i s, s ∈ M₀ ∨ s ∉ legs (C ∪ T) → L i s = none) (x : ι → ℂ) :
    ∑ c, ∑ c', (if DD C T M₀ c c' then wO r (C ∪ T) T M₀ c else 0) * ZT r T (M₀ ∪ N) (yy C T M₀ L x c c') =
      (Fintype.card (Ends T → Bool) : ℝ) * Fintype.card (Ends T → Fin 2) * Zg r (C ∪ T) (M₀ ∪ N) L x := by
  obtain ⟨c₁, h1⟩ : ∃ c₁ : ℝ, c₁ = Fintype.card (Ends T → Bool) := ⟨_, rfl⟩
  obtain ⟨c₂, h2⟩ : ∃ c₂ : ℝ, c₂ = Fintype.card (Ends T → Fin 2) := ⟨_, rfl⟩
  have sub : T ⊆ C ∪ T := subset_union_right
  rw [← h1, ← h2]
  have owN : ∀ s b, ow (M₀ ∪ N) T s b ↔ ow M₀ T s b := fun s b =>
    ⟨fun o => ⟨o.1, fun k => o.2 (mem_union_left _ k)⟩, fun o => ⟨o.1, fun k => (mem_union.1 k).elim o.2 fun q => hN s q b⟩⟩
  have wN : ∀ c, wO r (C ∪ T) T (M₀ ∪ N) c = wO r (C ∪ T) T M₀ c := fun c => prod_congr rfl fun e _ => if_congr (owN _ _) rfl rfl
  obtain ⟨F, hF⟩ : ∃ F : (Ends (C ∪ T) → Bool) → (Ends (C ∪ T) → Fin 2) → ℝ, ∀ q σ, F q σ = if Tied (M₀ ∪ N) q σ then
    wgt r q * ‖∑ i, x i * (VM (C ∪ T) (M₀ ∪ N) (L i) (eL true q) (eL 0 σ) : ℂ)‖ ^ 2 else 0 := ⟨_, fun _ _ => rfl⟩
  have P : ∀ a a' c c', F (ov true (M₀ ∪ N) T (C ∪ T) a c) (ov 0 (M₀ ∪ N) T (C ∪ T) a' c') = (if DD C T M₀ c c' then wO r (C ∪ T) T M₀ c else 0) *
      (if Tied (M₀ ∪ N) a a' then wT r T (M₀ ∪ N) a * ‖∑ μ, yy C T M₀ L x c c' μ * (VM T (M₀ ∪ N) (ex μ) (qT T (eL true a)) (eL 0 a') : ℂ)‖ ^ 2 else 0) := by
    intro a a' c c'
    rw [hF]
    by_cases t : Tied (M₀ ∪ N) (ov true (M₀ ∪ N) T (C ∪ T) a c) (ov 0 (M₀ ∪ N) T (C ∪ T) a' c')
    · obtain ⟨t1, t2⟩ := (tied_ov sub).1 t
      have t2' : ∀ s : ↥(sites (C ∪ T)), s.1 ∉ sites T → s.1 ∉ M₀ → (∀ b, c (s, b) = true) ∧ c' (s, true) = c' (s, false) := fun s a1 a2 =>
        t2 s a1 fun k => (mem_union.1 k).elim a2 fun q => a1 (mem_sites'.2 (Or.inl (hN _ q _)))
      rw [if_pos t, if_pos t1, wgt_ov r sub, wN]
      by_cases D : ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₀ → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false
      · rw [if_pos (show DD C T M₀ c c' from ⟨t2', D⟩), amp_loc h hN L hL x t1 t2 D]; ring
      · rw [if_neg (show ¬DD C T M₀ c c' from fun q => D q.2), zero_mul]
        push_neg at D
        obtain ⟨s, s1, b, s2, s3⟩ := D
        have o : ¬ow (M₀ ∪ N) T s.1 b := fun o => s2 (mem_union_right _ (o.2 (mem_union_left _ s1)))
        have z : ∀ i, VM (C ∪ T) (M₀ ∪ N) (L i) (eL true (ov true (M₀ ∪ N) T (C ∪ T) a c)) (eL 0 (ov 0 (M₀ ∪ N) T (C ∪ T) a' c')) = 0 := fun i =>
          VM_zero s.2 (mem_union_left _ s1) s2 (by rw [eL_in true _ s.2, ov_out (e := (s, b)) o]; simpa using s3)
        simp [z]
    · rw [if_neg t]
      by_cases t1 : Tied (M₀ ∪ N) a a'
      · rw [if_neg, zero_mul]
        exact fun D => t ((tied_ov sub).2 ⟨t1, fun s a1 a2 => D.1 s a1 fun k => a2 (mem_union_left _ k)⟩)
      · rw [if_neg t1, mul_zero]
  have A : ∑ c, ∑ c', (if DD C T M₀ c c' then wO r (C ∪ T) T M₀ c else 0) * ZT r T (M₀ ∪ N) (yy C T M₀ L x c c') = c₁ * c₂ * Zg r (C ∪ T) (M₀ ∪ N) L x := by
    calc _ = ∑ c, ∑ c', ∑ a, ∑ a', F (ov true (M₀ ∪ N) T (C ∪ T) a c) (ov 0 (M₀ ∪ N) T (C ∪ T) a' c') := by
          refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
          unfold ZT; rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun a' _ => (P a a' c c').symm
      _ = ∑ c, ∑ a, ∑ c', ∑ a', F (ov true (M₀ ∪ N) T (C ∪ T) a c) (ov 0 (M₀ ∪ N) T (C ∪ T) a' c') := sum_congr rfl fun c _ => sum_comm
      _ = ∑ c, ∑ a, c₂ * ∑ σ, F (ov true (M₀ ∪ N) T (C ∪ T) a c) σ := by
          rw [h2]; exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => avg 0 (M₀ ∪ N) sub fun σ => F (ov true (M₀ ∪ N) T (C ∪ T) a c) σ
      _ = c₂ * (c₁ * ∑ q, ∑ σ, F q σ) := by
          simp only [← mul_sum]
          rw [h1, avg true (M₀ ∪ N) sub fun q => ∑ σ, F q σ]
      _ = _ := by
          have : ∑ q, ∑ σ, F q σ = Zg r (C ∪ T) (M₀ ∪ N) L x := sum_congr rfl fun q _ => sum_congr rfl fun σ _ => hF q σ
          rw [this]; ring
  exact A
theorem loc_ex (h : Disjoint C T) (L : ι → Label) (hL : ∀ i s, s ∈ M₀ ∨ s ∉ legs (C ∪ T) → L i s = none) (x : ι → ℂ) :
    ∑ c, ∑ c', (if DD C T M₀ c c' then wO r (C ∪ T) T M₀ c else 0) * ZT r T M₀ (yy C T M₀ L x c c') =
      (Fintype.card (Ends T → Bool) : ℝ) * Fintype.card (Ends T → Fin 2) * Zg r (C ∪ T) M₀ L x := by
  have := loc_exN (N := ∅) (r := r) h (fun s hs => absurd hs (notMem_empty s)) L hL x
  rwa [union_empty] at this
/-- the labels of the board go into the vector on the labels of `T` -/
theorem yy_yr {M₁ : Finset Site} (L : ι → Label) (x : ι → ℂ) (hL : ∀ i, ∀ s ∈ sites C, L i s = none) (sT : ∀ s : ↥(sh C T \ M₁), s.1 ∈ legs T) (v : All T → ℂ) (c : Ends (C ∪ T) → Bool) (c' : Ends (C ∪ T) → Fin 2) :
    ∑ μ, yy C T M₁ L x c c' μ * v μ = ∑ μ, (∑ i, x i * v fun s => put (sh C T \ M₁) (L i) (fun s' => μ ⟨s'.1, sT s'⟩) s.1) * yr C T M₁ ∅ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) c c' μ := by
  have e1 : mq (B := C ∪ T) ∅ (fun _ => none) c = c := funext fun e => if_neg (notMem_empty _)
  have e2 : ms (B := C ∪ T) ∅ (fun _ => none) c' = c' := funext fun e => if_neg (notMem_empty _)
  have l : ∑ μ, yy C T M₁ L x c c' μ * v μ = ∑ i, ∑ m : ↥(sh C T \ M₁) → Option (Fin 2),
      x i * (VM C M₁ (put _ (L i) (flp m)) (qT C (eL true c)) (putE _ (eL 0 c') m) : ℂ) * v fun s => put (sh C T \ M₁) (L i) m s.1 := by
    simp only [yy, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' univ, if_pos (mem_univ _)]
  have k : ∀ μ, yr C T M₁ ∅ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) c c' μ = ∑ m : ↥(sh C T \ M₁) → Option (Fin 2), if μ = (fun s => put (sh C T \ M₁) (fun _ => none) m s.1) then
      (VM C M₁ (put _ (fun _ => none) (flp m)) (qT C (eL true c)) (putE _ (eL 0 c') m) : ℂ) else 0 := fun μ => by
    unfold yr; rw [Fintype.sum_unique, e1, e2]; unfold yy; rw [Fintype.sum_unique]; simp only [one_mul]
  rw [l]
  simp only [k, mul_sum]
  rw [sum_comm, sum_comm (s := univ (α := All T))]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' univ, if_pos (mem_univ _), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have a : (fun s' : ↥(sh C T \ M₁) => put (sh C T \ M₁) (fun _ => none) m s'.1) = m := funext fun s' => put_in s'.2
  have b : VM C M₁ (put (sh C T \ M₁) (L i) (flp m)) (qT C (eL true c)) (putE _ (eL 0 c') m) = VM C M₁ (put (sh C T \ M₁) (fun _ => none) (flp m)) (qT C (eL true c)) (putE _ (eL 0 c') m) := by
    refine VM_congr (fun s hs => ?_) _ _
    by_cases q : s ∈ sh C T \ M₁
    · rw [put_in q, put_in q]
    · rw [put_out q, put_out q]; exact hL i s (mem_filter.1 hs).1
  simp only [a, b]; ring
/-- **the region**: `Zg` of the board is a sum of raw functionals of `C` -/
theorem region_raw {M : Finset Site} (h : Disjoint C T) (hr : 0 < r) (L : ι → Label) (hL : ∀ i s, s ∈ M ∨ s ∉ legs (C ∪ T) → L i s = none) (hC : ∀ s ∈ sites C, s ∉ legs (C ∪ T)) (x : ι → ℂ) :
    ∃ (n : ℕ) (x' : Fin n → All C → ℂ), ∀ N : Finset Site, (∀ s ∈ N, ∀ b, nb s b ∈ C) →
      Zg r (C ∪ T) (M ∪ N) L x = ∑ k, Zr r C (M ∪ N) (legs C \ M) (fun μ : All C => ex μ) (x' k) := by
  obtain ⟨S, hS⟩ : ∃ S, S = sh C T \ M := ⟨_, rfl⟩
  have sT : ∀ s ∈ S, s ∈ legs T ∧ s ∈ legs C ∧ s ∉ M := fun s hs => by
    rw [hS] at hs
    obtain ⟨a, b⟩ := mem_sdiff.1 hs
    exact ⟨mem_filter.2 ⟨(mem_inter.1 a).2, (deg_sh h a).2⟩, mem_filter.2 ⟨(mem_inter.1 a).1, (deg_sh h a).1⟩, b⟩
  have hO : ∀ s ∈ legs C, s ∉ M → s ∈ S := fun s hs m => by
    have sC := (mem_filter.1 hs).1
    rw [hS]
    refine mem_sdiff.2 ⟨mem_inter.2 ⟨sC, ?_⟩, m⟩
    by_contra n
    refine not_leg (fun b => ?_) hs
    by_contra k
    refine hC s sC (leg_out (b := b) (sites_mono subset_union_left sC) fun q => ?_)
    exact (mem_union.1 q).elim k fun q => n (in_sites q)
  obtain ⟨v, hv⟩ : ∃ v : (Ends T → Bool) × (Ends T → Fin 2) → All T → ℂ, ∀ p μ, v p μ = ∑ i, x i * (VM T M (ex fun s : ↥(legs T) => put S (L i) (fun s' => μ ⟨s'.1, (sT _ s'.2).1⟩) s.1) (qT T (eL true p.1)) (eL 0 p.2) : ℂ) := ⟨_, fun _ _ => rfl⟩
  choose X H using fun p => lose_form (r := r) (S := S) h hr M ∅ (by rw [union_empty, hS]) (fun s hs => by
    by_cases m : s ∈ M
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_union_right _ (hO s hs m))) (fun s _ k => (sT s ((mem_union.1 k).resolve_left (notMem_empty s))).2.1) (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) (v p)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (Fintype.card (Ends T → Bool) : ℝ) * Fintype.card (Ends T → Fin 2) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; exact mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  obtain ⟨u, hu⟩ : ∃ u : (Ends T → Bool) × (Ends T → Fin 2) → ℝ, ∀ p, u p = if Tied M p.1 p.2 then wT r T M p.1 / K else 0 := ⟨_, fun _ => rfl⟩
  have u0 : ∀ p, 0 ≤ u p := fun p => by
    rw [hu]; split_ifs
    · exact div_nonneg (prod_nonneg fun e _ => by split_ifs <;> first | exact zero_le_one | exact hr.le) K0.le
    · exact le_rfl
  have eS : ∅ ∪ S = legs C \ M := by
    ext s; rw [empty_union, mem_sdiff]; exact ⟨fun q => (sT s q).2, fun q => hO s q.1 q.2⟩
  let e := (Fintype.equivFin ((Ends T → Bool) × (Ends T → Fin 2))).symm
  refine ⟨_, fun k μ => (Real.sqrt (u (e k)) : ℂ) * X (e k) μ, fun N hN => ?_⟩
  have nT : ∀ s ∈ sites T, s ∉ N := fun s hs k => not_site h.symm (hN s k) hs
  have mM : ∀ s ∈ sites T, s ∈ M ∪ N ↔ s ∈ M := fun s hs => ⟨fun k => (mem_union.1 k).resolve_right (nT s hs), fun k => mem_union_left _ k⟩
  have hS' : sh C T \ (M ∪ N) = S := by
    rw [hS]; ext s; rw [mem_sdiff, mem_sdiff]
    exact and_congr_right fun k => not_congr (mM s (mem_inter.1 k).2)
  have r1 : ∑ k, Zr r C (M ∪ N) (legs C \ M) (fun μ : All C => ex μ) (fun μ => (Real.sqrt (u (e k)) : ℂ) * X (e k) μ) = ∑ p, u p * Zr r C (M ∪ N) (legs C \ M) (fun μ : All C => ex μ) (X p) := by
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun k _ => ?_
    rw [Zr_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (u0 _)]
  rw [r1]
  have main := loc_ex (M₀ := M ∪ N) (r := r) h L (fun i s k => by
    rcases k with k | k
    · rcases mem_union.1 k with k | k
      · exact hL i s (Or.inl k)
      · exact hL i s (Or.inr (hC s (in_sites (hN s k true))))
    · exact hL i s (Or.inr k)) x
  rw [← hK] at main
  have tie : ∀ a a', Tied (R := T) (M ∪ N) a a' ↔ Tied M a a' := fun a a' => by unfold Tied; exact forall_congr' fun s => by rw [mM s.1 s.2]
  have wt : ∀ a, wT r T (M ∪ N) a = wT r T M a := fun a => prod_congr rfl fun e _ => if_congr (by unfold ow; exact and_congr_right fun k => by rw [mM _ k]) rfl rfl
  have vm : ∀ (μ : All T) q σ, VM T (M ∪ N) (ex μ) q σ = VM T M (ex μ) q σ := fun μ q σ => VM_ext mM (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
  have pe : ∀ (S1 S2 : Finset Site) (_ : S1 = S2) (l : Label) (μ : All T) (a1 : ∀ s : ↥S1, s.1 ∈ legs T) (a2 : ∀ s : ↥S2, s.1 ∈ legs T),
      (fun s : ↥(legs T) => put S1 l (fun s' => μ ⟨s'.1, a1 s'⟩) s.1) = fun s : ↥(legs T) => put S2 l (fun s' => μ ⟨s'.1, a2 s'⟩) s.1 := by rintro S1 _ rfl l μ a1 a2; rfl
  have amp : ∀ p c c', ∑ μ, yy C T (M ∪ N) L x c c' μ * (VM T M (ex μ) (qT T (eL true p.1)) (eL 0 p.2) : ℂ) = ∑ μ, v p μ * yr C T (M ∪ N) ∅ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) c c' μ := fun p c c' => by
    rw [yy_yr L x (fun i s hs => hL i s (Or.inr (hC s hs))) (fun s => (sT s.1 (by rw [← hS']; exact s.2)).1) (fun μ => (VM T M (ex μ) (qT T (eL true p.1)) (eL 0 p.2) : ℂ))]
    refine sum_congr rfl fun μ _ => ?_
    rw [hv]; congr 1
    exact sum_congr rfl fun i _ => by rw [pe _ _ hS' (L i) μ _ fun s => (sT _ s.2).1]
  have dd : ∀ c c', (if DD C T (M ∪ N) c c' then wO r (C ∪ T) T (M ∪ N) c else 0) = if DR C T (M ∪ N) ∅ c c' then wO r (C ∪ T) T (M ∪ N) c else 0 := fun c c' =>
    if_congr (and_congr Iff.rfl (forall_congr' fun s => ⟨fun q a _ => q a, fun q a => q a (notMem_empty _)⟩)) rfl rfl
  have H' : ∀ p, ∑ c, ∑ c', (if DR C T (M ∪ N) ∅ c c' then wO r (C ∪ T) T (M ∪ N) c else 0) * ‖∑ μ, v p μ * yr C T (M ∪ N) ∅ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) c c' μ‖ ^ 2 =
      Zr r C (M ∪ N) (legs C \ M) (fun μ : All C => ex μ) (X p) := fun p => by
    have := H p N hN
    rwa [union_empty, eS] at this
  refine mul_left_cancel₀ K0.ne' (main.symm.trans ?_)
  have z : ∀ c c', ZT r T (M ∪ N) (yy C T (M ∪ N) L x c c') = ∑ p, K * u p * ‖∑ μ, v p μ * yr C T (M ∪ N) ∅ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) c c' μ‖ ^ 2 := fun c c' => by
    unfold ZT
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    rw [← amp (a, a') c c', hu, if_congr (tie a a') rfl rfl, wt]
    simp only [vm]
    by_cases t : Tied M a a'
    · rw [if_pos t, if_pos t]; field_simp
    · rw [if_neg t, if_neg t]; ring
  calc _ = ∑ c, ∑ c', ∑ p, (K * u p) * ((if DR C T (M ∪ N) ∅ c c' then wO r (C ∪ T) T (M ∪ N) c else 0) * ‖∑ μ, v p μ * yr C T (M ∪ N) ∅ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) c c' μ‖ ^ 2) :=
        sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by rw [z, dd, mul_sum]; exact sum_congr rfl fun p _ => by ring
    _ = ∑ c, ∑ p, ∑ c', (K * u p) * ((if DR C T (M ∪ N) ∅ c c' then wO r (C ∪ T) T (M ∪ N) c else 0) * ‖∑ μ, v p μ * yr C T (M ∪ N) ∅ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) c c' μ‖ ^ 2) :=
        sum_congr rfl fun c _ => sum_comm
    _ = ∑ p, ∑ c, ∑ c', (K * u p) * ((if DR C T (M ∪ N) ∅ c c' then wO r (C ∪ T) T (M ∪ N) c else 0) * ‖∑ μ, v p μ * yr C T (M ∪ N) ∅ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) c c' μ‖ ^ 2) := sum_comm
    _ = ∑ p, (K * u p) * Zr r C (M ∪ N) (legs C \ M) (fun μ : All C => ex μ) (X p) := sum_congr rfl fun p _ => by simp only [← mul_sum]; rw [H']
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
end
/-- **`Z` of a board against the region `C`**: both triangles at every step of `C` lie in the board -/
theorem cut_region {B C : Finset Tri} {M : Finset Site} {e : Site} {r : ℝ} (hr : 0 < r) (in2 : ∀ s ∈ sites C, ∀ b, nb s b ∈ B) (CB : C ⊆ B) (hM : ∀ s ∈ M, ∀ b, nb s b ∈ B) (he : ∀ b, nb e b ∈ C)
    (x : Lab B → ℂ) (pos : 0 < Z r B M x) : Z r B (insert e M) x / Z r B M x ∈ CutR r C (M.filter fun s => s ∈ sites C) e := by
  obtain ⟨T, d, rfl⟩ : ∃ T, Disjoint C T ∧ B = C ∪ T := ⟨B \ C, disjoint_sdiff, (union_sdiff_of_subset CB).symm⟩
  obtain ⟨n, x', H⟩ := region_raw (M := M) d hr (fun l : Lab (C ∪ T) => l.ext) (fun l s k => put_out fun q => k.elim (fun k => not_leg (hM s k) q) fun k => k q) (fun s hs => not_leg (in2 s hs)) x
  have a := H ∅ fun s hs => absurd hs (notMem_empty s)
  have b := H {e} fun s hs => by rw [mem_singleton.1 hs]; exact he
  rw [union_empty] at a
  rw [union_comm M {e}, ← insert_eq] at b
  have W : ∀ s ∈ sites C, s ∈ legs C \ M ↔ s ∈ legs C \ M.filter (fun s => s ∈ sites C) := fun s hs => by rw [mem_sdiff, mem_sdiff, mem_filter]; exact and_congr_right fun _ => not_congr ⟨fun q => ⟨q, hs⟩, fun q => q.1⟩
  have a' : Z r (C ∪ T) M x = ∑ k, Zr r C (M.filter fun s => s ∈ sites C) (legs C \ M.filter fun s => s ∈ sites C) (fun μ : All C => ex μ) (x' k) := by
    rw [Z_Zg, a]
    exact sum_congr rfl fun k _ => Zr_congr (fun s hs => by rw [mem_filter]; exact ⟨fun q => ⟨q, hs⟩, fun q => q.1⟩) W (fun _ _ _ _ => rfl) _
  have b' : Z r (C ∪ T) (insert e M) x = ∑ k, Zr r C (insert e (M.filter fun s => s ∈ sites C)) (legs C \ M.filter fun s => s ∈ sites C) (fun μ : All C => ex μ) (x' k) := by
    rw [Z_Zg, b]
    exact sum_congr rfl fun k _ => Zr_congr (fun s hs => by rw [mem_insert, mem_insert, mem_filter]; exact or_congr_right ⟨fun q => ⟨q, hs⟩, fun q => q.1⟩) W (fun _ _ _ _ => rfl) _
  rw [a'] at pos ⊢
  exact ⟨n, x', pos, by rw [b']⟩
#print axioms cut_region
end KagomeGap.Kagome
