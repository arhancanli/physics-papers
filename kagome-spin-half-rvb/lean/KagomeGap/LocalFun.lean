import KagomeGap.Lose

/-! **The three clauses of `Local` for the functionals of the text, on the forms `ZT` of the window**. `loc_raw_ex`: `loc_raw` with its weights and vectors written out, the same ones
as in `lose_fun`. `cut_fun`: the same vectors in the state with `w` cut. What is left for `LocalC (RatRaw r)`: `ZT` of the window against `form` of Certificate.lean (place, direction, mirror image). -/

namespace KagomeGap.Kagome
open Finset
section
variable {C T : Finset Tri} {N : Finset Site}

/-- `loc_raw`, explicit -/
theorem loc_raw_ex (h : Disjoint C T) (M₀ W : Finset Site) (hW : ∀ s ∈ W, s ∉ sites T) {ι : Type*} [Fintype ι] (o : ι → Label) (r : ℝ) (x : ι → ℂ) (hN : ∀ s ∈ N, ∀ b, nb s b ∈ T) :
    ∑ c, ∑ c', (if DR C T (M₀ ∪ W) W c c' then wO r (C ∪ T) T (M₀ ∪ W) c else 0) * ZT r T (M₀ ∪ W ∪ N) (yr C T (M₀ ∪ W) W o x c c') =
      (Fintype.card (Ends T → Bool) : ℝ) * Fintype.card (Ends T → Fin 2) * Zr r (C ∪ T) (M₀ ∪ N) W o x := by
  obtain ⟨M₁, hM⟩ : ∃ M₁, M₁ = M₀ ∪ W := ⟨_, rfl⟩
  have WM : W ⊆ M₁ := by rw [hM]; exact subset_union_right
  rw [← hM]
  obtain ⟨c₁, h1⟩ : ∃ c₁ : ℝ, c₁ = Fintype.card (Ends T → Bool) := ⟨_, rfl⟩
  obtain ⟨c₂, h2⟩ : ∃ c₂ : ℝ, c₂ = Fintype.card (Ends T → Fin 2) := ⟨_, rfl⟩
  have sub : T ⊆ C ∪ T := subset_union_right
  rw [← h1, ← h2]
  have eU : M₀ ∪ N ∪ W = M₁ ∪ N := by rw [hM, union_right_comm]
  have owN : ∀ s b, ow (M₁ ∪ N) T s b ↔ ow M₁ T s b := fun s b =>
    ⟨fun o => ⟨o.1, fun k => o.2 (mem_union_left _ k)⟩, fun o => ⟨o.1, fun k => (mem_union.1 k).elim o.2 fun q => hN s q b⟩⟩
  have wN : ∀ c, wO r (C ∪ T) T (M₁ ∪ N) c = wO r (C ∪ T) T M₁ c := fun c => prod_congr rfl fun e _ => if_congr (owN _ _) rfl rfl
  obtain ⟨F, hF⟩ : ∃ F : (Ends (C ∪ T) → Bool) → (Ends (C ∪ T) → Fin 2) → ℝ, ∀ q σ, F q σ = if Tied (M₁ ∪ N) q σ then
    wgt r q * ‖∑ i, x i * (VM (C ∪ T) (M₁ ∪ N) (fun _ => none) (eL true (mq W (o i) q)) (eL 0 (ms W (o i) σ)) : ℂ)‖ ^ 2 else 0 := ⟨_, fun _ _ => rfl⟩
  have P : ∀ a a' c c', F (ov true (M₁ ∪ N) T (C ∪ T) a c) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c') = (if DR C T M₁ W c c' then wO r (C ∪ T) T M₁ c else 0) *
      (if Tied (M₁ ∪ N) a a' then wT r T (M₁ ∪ N) a * ‖∑ μ, yr C T M₁ W o x c c' μ * (VM T (M₁ ∪ N) (ex μ) (qT T (eL true a)) (eL 0 a') : ℂ)‖ ^ 2 else 0) := by
    intro a a' c c'
    rw [hF]
    by_cases t : Tied (M₁ ∪ N) (ov true (M₁ ∪ N) T (C ∪ T) a c) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c')
    · obtain ⟨t1, t2⟩ := (tied_ov sub).1 t
      have t2' : ∀ s : ↥(sites (C ∪ T)), s.1 ∉ sites T → s.1 ∉ M₁ → (∀ b, c (s, b) = true) ∧ c' (s, true) = c' (s, false) := fun s a1 a2 =>
        t2 s a1 fun k => (mem_union.1 k).elim a2 fun q => a1 (mem_sites'.2 (Or.inl (hN _ q _)))
      rw [if_pos t, if_pos t1, wgt_ov r sub, wN]
      by_cases D : ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ → s.1 ∉ W → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false
      · rw [if_pos (show DR C T M₁ W c c' from ⟨t2', D⟩), amp_raw h hN hW WM o x t1 ⟨t2', D⟩]; ring
      · rw [if_neg (show ¬DR C T M₁ W c c' from fun q => D q.2), zero_mul]
        push_neg at D
        obtain ⟨s, s1, s0, b, s2, s3⟩ := D
        have n : ¬ow (M₁ ∪ N) T s.1 b := fun n => s2 (mem_union_right _ (n.2 (mem_union_left _ s1)))
        have z : ∀ i, VM (C ∪ T) (M₁ ∪ N) (fun _ => none) (eL true (mq W (o i) (ov true (M₁ ∪ N) T (C ∪ T) a c))) (eL 0 (ms W (o i) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c'))) = 0 := fun i =>
          VM_zero s.2 (mem_union_left _ s1) s2 (by rw [mq_ov hW, eL_in true _ s.2, ov_out (e := (s, b)) n]; simp only [mq, if_neg s0]; simpa using s3)
        simp [z]
    · rw [if_neg t]
      by_cases t1 : Tied (M₁ ∪ N) a a'
      · rw [if_neg, zero_mul]
        exact fun D => t ((tied_ov sub).2 ⟨t1, fun s a1 a2 => D.1 s a1 fun k => a2 (mem_union_left _ k)⟩)
      · rw [if_neg t1, mul_zero]
  have A : ∑ c, ∑ c', (if DR C T M₁ W c c' then wO r (C ∪ T) T M₁ c else 0) * ZT r T (M₁ ∪ N) (yr C T M₁ W o x c c') = c₁ * c₂ * Zr r (C ∪ T) (M₀ ∪ N) W o x := by
    calc _ = ∑ c, ∑ c', ∑ a, ∑ a', F (ov true (M₁ ∪ N) T (C ∪ T) a c) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c') := by
          refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
          unfold ZT; rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun a' _ => (P a a' c c').symm
      _ = ∑ c, ∑ a, ∑ c', ∑ a', F (ov true (M₁ ∪ N) T (C ∪ T) a c) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c') := sum_congr rfl fun c _ => sum_comm
      _ = ∑ c, ∑ a, c₂ * ∑ σ, F (ov true (M₁ ∪ N) T (C ∪ T) a c) σ := by
          rw [h2]; exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => avg 0 (M₁ ∪ N) sub fun σ => F (ov true (M₁ ∪ N) T (C ∪ T) a c) σ
      _ = c₂ * (c₁ * ∑ q, ∑ σ, F q σ) := by
          simp only [← mul_sum]
          rw [h1, avg true (M₁ ∪ N) sub fun q => ∑ σ, F q σ]
      _ = _ := by
          have : ∑ q, ∑ σ, F q σ = Zr r (C ∪ T) (M₀ ∪ N) W o x := by
            unfold Zr; rw [eU]; exact sum_congr rfl fun q _ => sum_congr rfl fun σ _ => hF q σ
          rw [this]; ring
  exact A
end
end KagomeGap.Kagome

namespace KagomeGap.Join
open KagomeFront Finset

theorem ofS_inj : Function.Injective ofS := by
  rintro ⟨a, b, d⟩ ⟨a', b', d'⟩ h
  simp only [ofS, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  obtain rfl := Fin.ext h
  rfl

/-- both triangles at the step that is tried are there -/
theorem tried_in {t : Fin 3} {z : Cell} {w : Try} (F : Fun t z) (fr : z.Free ((0, 0), 1) w) {s : Kagome.Site} (hs : ofS s = Win.stp w.1 w.2) (b : Bool) : Kagome.nb s b ∈ F.B :=
  (F.hB _).2 (fr.tri _ (seed_win (by rw [← hs]; exact nb_sides s b)))

/-- **with `w` cut the same vectors give a functional of the state `z.cut w`** -/
theorem cut_fun {t : Fin 3} {z : Cell} {w : Try} (F : Fun t z) (fr : z.Free ((0, 0), 1) w) {s : Kagome.Site} (hs : ofS s = Win.stp w.1 w.2) (r : ℝ) :
    ∃ G : Fun t (z.cut w), G.B = F.B ∧ ∀ N, G.raw r (G.M ∪ N) = F.raw r (F.M ∪ insert s N) := by
  have hb := tried_in F fr hs
  have hM : ∀ u, u ∈ insert s F.M ↔ u ∈ Kagome.sites F.B ∧ (ofS u ∈ (z.cut w).M ∨ ofS u ∈ behind t) := fun u => by
    change _ ↔ u ∈ Kagome.sites F.B ∧ (ofS u ∈ insert (Win.stp w.1 w.2) z.M ∨ ofS u ∈ behind t)
    rw [mem_insert, F.hM, Set.mem_insert_iff, ← hs, ofS_inj.eq_iff]
    constructor
    · rintro (rfl | ⟨q1, q2⟩)
      · exact ⟨Kagome.in_sites (hb true), Or.inl (Or.inl rfl)⟩
      · exact ⟨q1, q2.imp Or.inr id⟩
    · rintro ⟨q1, (q | q) | q⟩
      · exact Or.inl q
      · exact Or.inr ⟨q1, Or.inl q⟩
      · exact Or.inr ⟨q1, Or.inr q⟩
  refine ⟨⟨F.B, F.hB, insert s F.M, hM, F.n, F.x⟩, rfl, fun N => ?_⟩
  have eW : Kagome.legs F.B \ insert s F.M = Kagome.legs F.B \ F.M := by
    ext u; rw [mem_sdiff, mem_sdiff, mem_insert]
    exact ⟨fun q => ⟨q.1, fun k => q.2 (Or.inr k)⟩, fun q => ⟨q.1, fun k => k.elim (fun e => Kagome.not_leg hb (e ▸ q.1)) q.2⟩⟩
  change ∑ k, Kagome.Zr r F.B (insert s F.M ∪ N) (Kagome.legs F.B \ insert s F.M) (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k) = ∑ k, Kagome.Zr r F.B (F.M ∪ insert s N) (Kagome.legs F.B \ F.M) (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k)
  rw [eW, insert_union, union_insert]

/-- **the window has no side at an open step to the lost part** -/
theorem win_W {t : Fin 3} {z : Cell} {w : Try} (F : Fun t z) (fr : z.Free ((0, 0), 1) w) {X : Finset Kagome.Tri} (hX : ∀ T, T ∈ X ↔ ofT T ∈ z.win w) : ∀ s ∈ F.W, s ∉ Kagome.sites X := fun s hs k => by
  obtain ⟨l, n⟩ := mem_sdiff.1 hs
  have sB := (mem_filter.1 l).1
  have nM : ofS s ∉ z.M := fun q => n ((F.hM s).2 ⟨sB, Or.inl q⟩)
  obtain ⟨b, hb⟩ : ∃ b, Kagome.nb s b ∈ X := (Kagome.mem_sites'.1 k).elim (fun k => ⟨_, k⟩) fun k => ⟨_, k⟩
  refine Kagome.not_leg (fun b' => ?_) l
  by_contra q
  have u : ofT (Kagome.nb s b') ∈ z.U := by
    by_contra p
    exact q ((F.hB _).2 p)
  exact nM (fr.step _ ((hX _).1 hb) _ u (ofS s) (nb_sides s b) (nb_sides s b'))
#print axioms Kagome.loc_raw_ex
#print axioms cut_fun
#print axioms win_W
end KagomeGap.Join
