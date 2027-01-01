import KagomeGap.CutProd

/-! **Locality (Lemma 3.1) with cut steps inside one part**: `V^M` of `C ∪ T`, `M` inside `T`, glued along the sites that `C` and `T` share. -/

namespace KagomeGap.Kagome
open Finset

theorem VM_glue {C T : Finset Tri} (h : Disjoint C T) {M : Finset Site} (hM : ∀ s ∈ M, s ∈ sites T ∧ s ∉ sites C) (l : Label)
    (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) (tied : ∀ s ∈ sites (C ∪ T), s ∉ M → σ s true = σ s false) :
    VM (C ∪ T) M l q σ = ∑ m : ↥(sh C T) → Option (Fin 2), VM T M (put _ l m) q σ * V C (put _ l (flp m)) (putS _ (fun s => σ s true) m) := by
  have one : ∀ c₁ : Choice C, ∀ c₂ : Choice T,
      (if Ok (C ∪ T) l (fun s => σ s true) ∧ CoversM M (joinE h (c₁, c₂)) l q then ampM (joinE h (c₁, c₂)) σ else 0) =
      ∑ m : ↥(sh C T) → Option (Fin 2), (if Ok T (put _ l m) (fun s => σ s true) ∧ CoversM M c₂ (put _ l m) q then ampM c₂ σ else 0) *
        (if Ok C (put _ l (flp m)) (putS _ (fun s => σ s true) m) ∧ Covers c₁ (put _ l (flp m)) then amp c₁ (putS _ (fun s => σ s true) m) else 0) := by
    intro c₁ c₂
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ↥(sh C T) → Option (Fin 2), ∀ s, m₀ s = if used c₂ s.1 = 0 then some (σ s.1 true) else none := ⟨_, fun _ => rfl⟩
    have okM : ∀ {R : Finset Tri} (c : Choice R) (l : Label), (Ok R l (fun s => σ s true) ∧ CoversM M c l q) ↔ ∀ s ∈ sites R,
        (deg R s = 1 → l s = none ∨ l s = some (σ s true)) ∧ (if s ∈ M then ∀ b, usedEnd c s b = (if q s b then 1 else 0)
          else used c s = if deg R s = 1 ∧ l s ≠ none then 0 else 1) := fun c l =>
      ⟨fun H s hs => ⟨fun d => H.1 s (mem_filter.2 ⟨hs, d⟩), H.2 s hs⟩,
        fun H => ⟨fun s hs => (H s (mem_filter.1 hs).1).1 (mem_filter.1 hs).2, fun s hs => (H s hs).2⟩⟩
    have nM : ∀ s ∈ sites C, s ∉ M := fun s hs q => (hM s q).2 hs
    have key : (Ok (C ∪ T) l (fun s => σ s true) ∧ CoversM M (joinE h (c₁, c₂)) l q) ↔
        ((Ok T (put _ l m₀) (fun s => σ s true) ∧ CoversM M c₂ (put _ l m₀) q) ∧
        (Ok C (put _ l (flp m₀)) (putS _ (fun s => σ s true) m₀) ∧ Covers c₁ (put _ l (flp m₀)))) := by
      rw [okM, okM, okcov]
      have per : ∀ s ∈ sites (C ∪ T), ((deg (C ∪ T) s = 1 → l s = none ∨ l s = some (σ s true)) ∧
          (if s ∈ M then ∀ b, usedEnd (joinE h (c₁, c₂)) s b = (if q s b then 1 else 0)
            else used (joinE h (c₁, c₂)) s = if deg (C ∪ T) s = 1 ∧ l s ≠ none then 0 else 1)) ↔
          (s ∈ sites T → (deg T s = 1 → put _ l m₀ s = none ∨ put _ l m₀ s = some (σ s true)) ∧
            (if s ∈ M then ∀ b, usedEnd c₂ s b = (if q s b then 1 else 0) else used c₂ s = if deg T s = 1 ∧ put _ l m₀ s ≠ none then 0 else 1)) ∧
          (s ∈ sites C → (deg C s = 1 → put _ l (flp m₀) s = none ∨ put _ l (flp m₀) s = some (putS _ (fun s => σ s true) m₀ s)) ∧
            used c₁ s = if deg C s = 1 ∧ put _ l (flp m₀) s ≠ none then 0 else 1) := by
        intro s hs
        by_cases hC : s ∈ sites C <;> by_cases hT : s ∈ sites T
        · have n : s ∈ sh C T := mem_inter.2 ⟨hC, hT⟩
          obtain ⟨d1, d2⟩ := deg_sh h n
          rw [deg_union h, d1, d2, if_neg (nM s hC), if_neg (nM s hC), used_join, put_in n, put_in n, putS_in n]
          simp only [hC, hT, true_implies, flp, hm₀]
          by_cases z : used c₂ s = 0
          · simp [z]
          · simp [z]; omega
        · have n : s ∉ sh C T := fun q => hT (mem_inter.1 q).2
          rw [deg_union h, deg_off hT, if_neg (nM s hC), used_join, used_off c₂ hT, put_out n, put_out n, putS_out n]
          simp only [hC, hT, add_zero, true_implies, false_implies, true_and]
        · have n : s ∉ sh C T := fun q => hC (mem_inter.1 q).1
          have z : ∀ b, usedEnd c₁ s b = 0 := fun b => usedEnd_off c₁ fun q => hC (mem_sites'.2 (by cases b; exacts [Or.inr q, Or.inl q]))
          simp only [usedEnd_join, z]
          rw [deg_union h, deg_off hC, used_join, used_off c₁ hC, put_out n]
          simp only [hC, hT, zero_add, true_implies, false_implies, and_true]
        · rw [sites_union] at hs
          exact ((mem_union.1 hs).elim hC hT).elim
      constructor
      · intro H
        exact ⟨fun s hs => ((per s (by rw [sites_union]; exact mem_union_right _ hs)).1 (H s (by rw [sites_union]; exact mem_union_right _ hs))).1 hs,
          fun s hs => ((per s (by rw [sites_union]; exact mem_union_left _ hs)).1 (H s (by rw [sites_union]; exact mem_union_left _ hs))).2 hs⟩
      · rintro ⟨H1, H2⟩ s hs
        exact (per s hs).2 ⟨H1 s, H2 s⟩
    rw [Finset.sum_eq_single m₀ ?_ fun q => absurd (mem_univ _) q]
    · by_cases hk : Ok (C ∪ T) l (fun s => σ s true) ∧ CoversM M (joinE h (c₁, c₂)) l q
      · rw [if_pos hk, if_pos (key.1 hk).1, if_pos (key.1 hk).2]
        have a1 : ampM (joinE h (c₁, c₂)) σ = amp c₁ (sS ∅ (fun _ => true) σ) * ampM c₂ σ := by
          rw [ampM_am, ← (tE h).prod_comp, Fintype.prod_sum_type]
          congr 1
          · rw [← amp_side c₁ (fun s hs => absurd hs (notMem_empty s)) fun s hs _ => tied s (by rw [sites_union]; exact mem_union_left _ hs) (nM s hs)]
            refine prod_congr rfl fun t _ => ?_
            rw [joinE_apply]; rfl
          · rw [ampM_am]
            refine prod_congr rfl fun t _ => ?_
            rw [joinE_apply]; rfl
        rw [a1, mul_comm]
        congr 1
        refine amp_congr _ fun s hs hu => ?_
        have e : sS ∅ (fun _ => true) σ s = σ s true := if_neg (notMem_empty s)
        rw [e]
        by_cases n : s ∈ sh C T
        · obtain ⟨d1, d2⟩ := deg_sh h n
          have := ((okM _ _).1 hk s (by rw [sites_union]; exact mem_union_left _ hs)).2
          rw [if_neg (nM s hs), used_join, deg_union h, d1, d2, if_neg fun q => absurd q.1 (by omega)] at this
          have this : used c₁ s + used c₂ s = 1 := this
          have z : used c₂ s = 0 := by omega
          rw [putS_in n, hm₀, if_pos z]; rfl
        · rw [putS_out n]
      · rw [if_neg hk]
        by_cases h1 : Ok T (put _ l m₀) (fun s => σ s true) ∧ CoversM M c₂ (put _ l m₀) q
        · rw [if_neg fun h2 => hk (key.2 ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
    · intro m _ hm
      by_cases h1 : Ok T (put _ l m) (fun s => σ s true) ∧ CoversM M c₂ (put _ l m) q
      · refine absurd (funext fun ⟨s, hs⟩ => ?_) hm
        have q := (okM _ _).1 h1 s (mem_inter.1 hs).2
        rw [put_in hs, (deg_sh h hs).2, if_neg (nM s (mem_inter.1 hs).1)] at q
        rw [hm₀]
        rcases e : m ⟨s, hs⟩ with _ | i
        · rw [e] at q
          have : used c₂ s = 1 := by simpa using q.2
          simp [this]
        · rw [e] at q
          have a : i = σ s true := by simpa using q.1
          have b : used c₂ s = 0 := by simpa using q.2
          simp [a, b]
      · rw [if_neg h1, zero_mul]
  rw [VM_sum, ← (joinE h).sum_comp, Fintype.sum_prod_type, sum_congr rfl fun c₁ _ => sum_congr rfl fun c₂ _ => one c₁ c₂]
  rw [sum_congr rfl fun c₁ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [VM_sum, V_sum, sum_comm, sum_mul_sum]
#print axioms VM_glue
end KagomeGap.Kagome
