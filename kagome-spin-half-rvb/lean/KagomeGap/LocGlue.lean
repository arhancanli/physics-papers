import KagomeGap.First2

/-! **Locality (Lemma 3.1 of the paper) for ANY cut steps, step 1**: `V^M` of `C ∪ T` glued along the open shared steps. `M` is arbitrary: inside `T`, inside `C`,
between them, and at the rim. A cut step between `C` and `T` gives one end to each part (`qT`). First1.lean is the case `M` inside `T`. -/

namespace KagomeGap.Kagome
open Finset

/-- only the ends that belong to a triangle of `T` -/
def qT (T : Finset Tri) (q : Site → Bool → Bool) : Site → Bool → Bool := fun s b => q s b && decide (nb s b ∈ T)
/-- `putS` at both ends -/
def putE (S : Finset Site) (σ : Site → Bool → Fin 2) (m : ↥S → Option (Fin 2)) : Site → Bool → Fin 2 := fun s b => putS S (fun s => σ s b) m s

theorem usedEnd_ne {R : Finset Tri} (c : Choice R) {t : ↥R} {f k : Fin 3} (h : c t = some f) (hk : f ≠ k) : usedEnd c (t.1.side k) t.1.up ≠ 0 := by
  unfold usedEnd
  exact card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ (t, k), rfl, rfl, f, h, hk⟩)

theorem ampM_congr {R : Finset Tri} (c : Choice R) {σ σ' : Site → Bool → Fin 2} (h : ∀ s ∈ sites R, ∀ b, usedEnd c s b ≠ 0 → σ s b = σ' s b) :
    ampM c σ = ampM c σ' := by
  rw [ampM_am, ampM_am]
  refine prod_congr rfl fun t _ => ?_
  have hs : ∀ k, t.1.side k ∈ sites R := fun k => mem_biUnion.2 ⟨t.1, t.2, mem_image_of_mem _ (mem_univ k)⟩
  have n1 : ∀ f : Fin 3, f ≠ f + 1 := by decide
  have n2 : ∀ f : Fin 3, f ≠ f + 2 := by decide
  rcases e : c t with _ | f
  · rfl
  · change sing (σ (t.1.side (f + 1)) t.1.up) (σ (t.1.side (f + 2)) t.1.up) = sing (σ' (t.1.side (f + 1)) t.1.up) (σ' (t.1.side (f + 2)) t.1.up)
    rw [h _ (hs _) _ (usedEnd_ne c e (n1 f)), h _ (hs _) _ (usedEnd_ne c e (n2 f))]

/-- what `VM` depends on -/
theorem VM_ext {R : Finset Tri} {M M' : Finset Site} {l : Label} {q q' : Site → Bool → Bool} {σ σ' : Site → Bool → Fin 2}
    (hM : ∀ s ∈ sites R, s ∈ M ↔ s ∈ M') (hq : ∀ s ∈ sites R, s ∈ M → ∀ b, q s b = q' s b) (hσ : ∀ s ∈ sites R, ∀ b, nb s b ∈ R → σ s b = σ' s b)
    (hl : ∀ s ∈ legs R, l s ≠ none → σ s true = σ' s true) : VM R M l q σ = VM R M' l q' σ' := by
  rw [VM_sum, VM_sum]
  refine sum_congr rfl fun c _ => ?_
  have a : ampM c σ = ampM c σ' := ampM_congr c fun s hs b hu => hσ s hs b (by_contra fun n => hu (usedEnd_off c n))
  rw [a]
  refine if_congr (and_congr (forall₂_congr fun s hs => ?_) (forall₂_congr fun s hs => ?_)) rfl rfl
  · by_cases n : l s = none
    · simp [n]
    · have := hl s hs n; simp only [this]
  · by_cases k : s ∈ M
    · rw [if_pos k, if_pos ((hM s hs).1 k)]; exact forall_congr' fun b => by rw [hq s hs k b]
    · rw [if_neg k, if_neg fun k' => k ((hM s hs).2 k')]

/-- an end without a triangle is not used -/
theorem VM_zero {R : Finset Tri} {M : Finset Site} {l : Label} {q : Site → Bool → Bool} {σ : Site → Bool → Fin 2} {s : Site} {b : Bool}
    (hs : s ∈ sites R) (hM : s ∈ M) (hb : nb s b ∉ R) (hq : q s b = true) : VM R M l q σ = 0 := by
  rw [VM_sum]
  refine sum_eq_zero fun c _ => if_neg fun H => ?_
  have := H.2 s hs
  rw [if_pos hM] at this
  have := this b
  rw [usedEnd_off c hb, hq] at this
  simp at this

theorem okM {R : Finset Tri} (M : Finset Site) (c : Choice R) (l : Label) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) :
    (Ok R l (fun s => σ s true) ∧ CoversM M c l q) ↔ ∀ s ∈ sites R, (deg R s = 1 → l s = none ∨ l s = some (σ s true)) ∧
      (if s ∈ M then ∀ b, usedEnd c s b = (if q s b then 1 else 0) else used c s = if deg R s = 1 ∧ l s ≠ none then 0 else 1) :=
  ⟨fun H s hs => ⟨fun d => H.1 s (mem_filter.2 ⟨hs, d⟩), H.2 s hs⟩,
    fun H => ⟨fun s hs => (H s (mem_filter.1 hs).1).1 (mem_filter.1 hs).2, fun s hs => (H s hs).2⟩⟩

section
variable {C T : Finset Tri} {M S : Finset Site}

/-- a cut step: each part sees its own ends -/
theorem per_cut (h : Disjoint C T) (c₁ : Choice C) (c₂ : Choice T) {s : Site} (q : Site → Bool → Bool) (hq : ∀ b, nb s b ∉ C ∪ T → q s b = false) :
    (∀ b, usedEnd (joinE h (c₁, c₂)) s b = if q s b then 1 else 0) ↔
      (s ∈ sites T → ∀ b, usedEnd c₂ s b = if qT T q s b then 1 else 0) ∧ (s ∈ sites C → ∀ b, usedEnd c₁ s b = if qT C q s b then 1 else 0) := by
  have e : ∀ b, (usedEnd c₁ s b + usedEnd c₂ s b = if q s b then 1 else 0) ↔
      (usedEnd c₂ s b = if qT T q s b then 1 else 0) ∧ (usedEnd c₁ s b = if qT C q s b then 1 else 0) := fun b => by
    by_cases hC : nb s b ∈ C
    · have hT : nb s b ∉ T := fun k => disjoint_left.1 h hC k
      rw [usedEnd_off c₂ hT]; simp [qT, hC, hT]
    · by_cases hT : nb s b ∈ T
      · rw [usedEnd_off c₁ hC]; simp [qT, hC, hT]
      · rw [usedEnd_off c₁ hC, usedEnd_off c₂ hT, hq b fun k => (mem_union.1 k).elim hC hT]; simp [qT, hC, hT]
  have off : ∀ {R : Finset Tri} (c : Choice R), s ∉ sites R → ∀ b, usedEnd c s b = if qT R q s b then 1 else 0 := fun {R} c n b => by
    have k : nb s b ∉ R := fun k => n (mem_sites'.2 (by cases b; exacts [Or.inr k, Or.inl k]))
    rw [usedEnd_off c k]; simp [qT, k]
  constructor
  · intro H
    have H' := fun b => (e b).1 (by have := H b; rw [usedEnd_join h] at this; exact this)
    exact ⟨fun _ b => (H' b).1, fun _ b => (H' b).2⟩
  · rintro ⟨H1, H2⟩ b
    rw [usedEnd_join h]
    refine (e b).2 ⟨?_, ?_⟩
    · by_cases k : s ∈ sites T
      · exact H1 k b
      · exact off c₂ k b
    · by_cases k : s ∈ sites C
      · exact H2 k b
      · exact off c₁ k b

theorem VM_glue' (h : Disjoint C T) (hS : S = sh C T \ M) (l : Label) (hl : ∀ s ∈ sites (C ∪ T), s ∈ M → l s = none)
    (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) (tied : ∀ s ∈ sites (C ∪ T), s ∉ M → σ s true = σ s false)
    (hq : ∀ s ∈ sites (C ∪ T), s ∈ M → ∀ b, nb s b ∉ C ∪ T → q s b = false) :
    VM (C ∪ T) M l q σ = ∑ m : ↥S → Option (Fin 2), VM T M (put S l m) (qT T q) σ * VM C M (put S l (flp m)) (qT C q) (putE S σ m) := by
  have mS : ∀ {s}, s ∈ S ↔ (s ∈ sites C ∧ s ∈ sites T) ∧ s ∉ M := fun {s} => by rw [hS, mem_sdiff, sh, mem_inter]
  have one : ∀ c₁ : Choice C, ∀ c₂ : Choice T,
      (if Ok (C ∪ T) l (fun s => σ s true) ∧ CoversM M (joinE h (c₁, c₂)) l q then ampM (joinE h (c₁, c₂)) σ else 0) =
      ∑ m : ↥S → Option (Fin 2), (if Ok T (put S l m) (fun s => σ s true) ∧ CoversM M c₂ (put S l m) (qT T q) then ampM c₂ σ else 0) *
        (if Ok C (put S l (flp m)) (fun s => putE S σ m s true) ∧ CoversM M c₁ (put S l (flp m)) (qT C q) then ampM c₁ (putE S σ m) else 0) := by
    intro c₁ c₂
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ↥S → Option (Fin 2), ∀ s, m₀ s = if used c₂ s.1 = 0 then some (σ s.1 true) else none := ⟨_, fun _ => rfl⟩
    have pe : ∀ s b, putE S σ m₀ s b = putS S (fun s => σ s b) m₀ s := fun _ _ => rfl
    have key : (Ok (C ∪ T) l (fun s => σ s true) ∧ CoversM M (joinE h (c₁, c₂)) l q) ↔
        ((Ok T (put S l m₀) (fun s => σ s true) ∧ CoversM M c₂ (put S l m₀) (qT T q)) ∧
        (Ok C (put S l (flp m₀)) (fun s => putE S σ m₀ s true) ∧ CoversM M c₁ (put S l (flp m₀)) (qT C q))) := by
      rw [okM, okM, okM]
      have per : ∀ s ∈ sites (C ∪ T), ((deg (C ∪ T) s = 1 → l s = none ∨ l s = some (σ s true)) ∧
          (if s ∈ M then ∀ b, usedEnd (joinE h (c₁, c₂)) s b = (if q s b then 1 else 0)
            else used (joinE h (c₁, c₂)) s = if deg (C ∪ T) s = 1 ∧ l s ≠ none then 0 else 1)) ↔
          (s ∈ sites T → (deg T s = 1 → put S l m₀ s = none ∨ put S l m₀ s = some (σ s true)) ∧
            (if s ∈ M then ∀ b, usedEnd c₂ s b = (if qT T q s b then 1 else 0) else used c₂ s = if deg T s = 1 ∧ put S l m₀ s ≠ none then 0 else 1)) ∧
          (s ∈ sites C → (deg C s = 1 → put S l (flp m₀) s = none ∨ put S l (flp m₀) s = some (putE S σ m₀ s true)) ∧
            (if s ∈ M then ∀ b, usedEnd c₁ s b = (if qT C q s b then 1 else 0) else used c₁ s = if deg C s = 1 ∧ put S l (flp m₀) s ≠ none then 0 else 1)) := by
        intro s hs
        by_cases hM : s ∈ M
        · have n : s ∉ S := fun k => (mS.1 k).2 hM
          rw [if_pos hM, if_pos hM, if_pos hM, put_out n, put_out n, hl s hs hM]
          have P := per_cut h c₁ c₂ q (hq s hs hM)
          constructor
          · intro H
            exact ⟨fun a => ⟨fun _ => Or.inl rfl, (P.1 H.2).1 a⟩, fun a => ⟨fun _ => Or.inl rfl, (P.1 H.2).2 a⟩⟩
          · intro H
            exact ⟨fun _ => Or.inl rfl, P.2 ⟨fun a => (H.1 a).2, fun a => (H.2 a).2⟩⟩
        · simp only [if_neg hM, pe]
          by_cases hC : s ∈ sites C <;> by_cases hT : s ∈ sites T
          · have n : s ∈ S := mS.2 ⟨⟨hC, hT⟩, hM⟩
            obtain ⟨d1, d2⟩ := deg_sh h (mem_inter.2 ⟨hC, hT⟩)
            rw [deg_union h, d1, d2, used_join, put_in n, put_in n, putS_in n]
            simp only [hC, hT, true_implies, flp, hm₀]
            by_cases z : used c₂ s = 0
            · simp [z]
            · simp [z]; omega
          · have n : s ∉ S := fun q => hT (mS.1 q).1.2
            rw [deg_union h, deg_off hT, used_join, used_off c₂ hT, put_out n, put_out n, putS_out n]
            simp only [hC, hT, add_zero, true_implies, false_implies, true_and]
          · have n : s ∉ S := fun q => hC (mS.1 q).1.1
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
        have a1 : ampM (joinE h (c₁, c₂)) σ = ampM c₁ σ * ampM c₂ σ := by
          rw [ampM_am, ← (tE h).prod_comp, Fintype.prod_sum_type]
          congr 1
          · rw [ampM_am]
            refine prod_congr rfl fun t _ => ?_
            rw [joinE_apply]; rfl
          · rw [ampM_am]
            refine prod_congr rfl fun t _ => ?_
            rw [joinE_apply]; rfl
        rw [a1, mul_comm]
        congr 1
        refine ampM_congr _ fun s hs b hu => ?_
        rw [pe]
        have hsB : s ∈ sites (C ∪ T) := by rw [sites_union]; exact mem_union_left _ hs
        by_cases n : s ∈ S
        · obtain ⟨d1, d2⟩ := deg_sh h (mem_inter.2 (mS.1 n).1)
          have := ((okM _ _ _ _ _).1 hk s hsB).2
          rw [if_neg (mS.1 n).2, used_join, deg_union h, d1, d2, if_neg fun q => absurd q.1 (by omega)] at this
          have this : used c₁ s + used c₂ s = 1 := this
          have u := used_ends c₁ s
          have u' : used c₁ s ≠ 0 := by cases b <;> omega
          have z : used c₂ s = 0 := by omega
          have tt : σ s b = σ s true := by
            cases b
            · exact (tied s hsB (mS.1 n).2).symm
            · rfl
          rw [putS_in n, hm₀, if_pos z, tt]; rfl
        · rw [putS_out n]
      · rw [if_neg hk]
        by_cases h1 : Ok T (put S l m₀) (fun s => σ s true) ∧ CoversM M c₂ (put S l m₀) (qT T q)
        · rw [if_neg fun h2 => hk (key.2 ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
    · intro m _ hm
      by_cases h1 : Ok T (put S l m) (fun s => σ s true) ∧ CoversM M c₂ (put S l m) (qT T q)
      · refine absurd (funext fun ⟨s, hs⟩ => ?_) hm
        have hs' := mS.1 hs
        have q := (okM _ _ _ _ _).1 h1 s hs'.1.2
        rw [put_in hs, (deg_sh h (mem_inter.2 hs'.1)).2, if_neg hs'.2] at q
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
  rw [VM_sum, VM_sum, sum_comm, sum_mul_sum]
end
#print axioms VM_glue'
end KagomeGap.Kagome
