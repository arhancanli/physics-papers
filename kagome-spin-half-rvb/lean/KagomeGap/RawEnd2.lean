import KagomeGap.RawEnd

/-! **After a loss, second half**: `end_raw`. -/

namespace KagomeGap.Kagome
open Finset
section
variable {C T B : Finset Tri} {M₀ M₁ N W W' S : Finset Site} {r : ℝ} {ι : Type*} [Fintype ι]

theorem prod_res (hC : C ⊆ B) (f : Site → Bool → ℝ) (hf : ∀ s b, nb s b ∉ C → f s b = 1) : ∏ e : Ends C, f e.1.1 e.2 = ∏ e : Ends B, f e.1.1 e.2 := by
  have g : ∀ R : Finset Tri, ∏ e : Ends R, f e.1.1 e.2 = ∏ s ∈ sites R, ∏ b, f s b := fun R => by
    rw [Fintype.prod_prod_type]; exact prod_coe_sort (sites R) fun s => ∏ b, f s b
  rw [g, g]
  exact prod_subset (sites_mono hC) fun s _ n => prod_eq_one fun b _ => hf s b fun k => n (in_sites k)

/-- conditions and weights of the dummies -/
noncomputable def uB (r : ℝ) (C T : Finset Tri) (M₁ W W' : Finset Site) (c : Ends (C ∪ T) → Bool) : ℝ :=
  (if ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ → s.1 ∉ W → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false then 1 else 0) *
    ∏ e : Ends (C ∪ T), if pD C W' e.1.1 e.2 then (if ow M₁ T e.1.1 e.2 then 1 else if c e then 1 else r) else 1

theorem wO_split (h : Disjoint C T) (hS : sh C T \ M₁ ⊆ W') (c : Ends (C ∪ T) → Bool) :
    (∏ e : Ends (C ∪ T), if pD C W' e.1.1 e.2 then (if ow M₁ T e.1.1 e.2 then 1 else if c e then 1 else r) else 1) *
      (∏ e : Ends C, if pD C W' e.1.1 e.2 then 1 else if rs (subset_union_left : C ⊆ C ∪ T) c e then 1 else r) = wO r (C ∪ T) T M₁ c := by
  obtain ⟨f, hf⟩ : ∃ f : Site → Bool → ℝ, ∀ s b, f s b = if pD C W' s b then 1 else if eL true c s b then 1 else r := ⟨_, fun _ _ => rfl⟩
  have e1 : (∏ e : Ends C, if pD C W' e.1.1 e.2 then 1 else if rs (subset_union_left : C ⊆ C ∪ T) c e then 1 else r) =
      ∏ e : Ends (C ∪ T), if pD C W' e.1.1 e.2 then 1 else if c e then 1 else r := by
    calc _ = ∏ e : Ends C, f e.1.1 e.2 := prod_congr rfl fun e _ => by
          rw [hf, eL_in true c (sites_mono subset_union_left e.1.2)]; rfl
      _ = ∏ e : Ends (C ∪ T), f e.1.1 e.2 := prod_res subset_union_left f fun s b k => by rw [hf, if_pos (show pD C W' s b from fun q => k q.1)]
      _ = _ := prod_congr rfl fun e _ => by rw [hf, eL_in true c e.1.2]
  rw [e1, ← prod_mul_distrib]; unfold wO
  refine prod_congr rfl fun e _ => ?_
  by_cases p : pD C W' e.1.1 e.2
  · rw [if_pos p, if_pos p, mul_one]
  · have p' : nb e.1.1 e.2 ∈ C ∧ e.1.1 ∉ W' := not_not.1 p
    have o : ¬ow M₁ T e.1.1 e.2 := fun o => by
      by_cases k : e.1.1 ∈ M₁
      · exact disjoint_left.1 h p'.1 (o.2 k)
      · exact p'.2 (hS (mem_sdiff.2 ⟨mem_inter.2 ⟨in_sites p'.1, o.1⟩, k⟩))
    rw [if_neg p, if_neg p, one_mul, if_neg o]

/-- own labels at the old steps and at the steps `S` to the lost window -/
def oE (S : Finset Site) (o : ι → Label) (p : ι × (↥S → Option (Fin 2))) : Label := put S (o p.1) p.2
noncomputable def xE (T : Finset Tri) (S : Finset Site) (x : ι → ℂ) (v : All T → ℂ) (p : ι × (↥S → Option (Fin 2))) : ℂ := x p.1 * v fun s => put S (fun _ => none) p.2 s.1

theorem amp_end (h : Disjoint C T) (hS : S = sh C T \ M₁) (o : ι → Label) (x : ι → ℂ) (v : All T → ℂ) (c : Ends (C ∪ T) → Bool) (c' : Ends (C ∪ T) → Fin 2) :
    ∑ μ, v μ * yr C T M₁ W o x c c' μ =
      Amp C (M₁ ∪ S) (W ∪ S) (oE S o) (xE T S x v) (rs (subset_union_left : C ⊆ C ∪ T) c) (rs (subset_union_left : C ⊆ C ∪ T) c') := by
  subst hS
  have V : ∀ i (m : ↥(sh C T \ M₁) → Option (Fin 2)), VM C M₁ (put (sh C T \ M₁) (fun _ => none) (flp m)) (qT C (eL true (mq W (o i) c))) (putE (sh C T \ M₁) (eL 0 (ms W (o i) c')) m) =
      VM C (M₁ ∪ sh C T \ M₁) (fun _ => none) (qT C (eL true (mq (W ∪ sh C T \ M₁) (oE (sh C T \ M₁) o (i, m)) (rs (subset_union_left : C ⊆ C ∪ T) c))))
        (eL 0 (ms (W ∪ sh C T \ M₁) (oE (sh C T \ M₁) o (i, m)) (rs (subset_union_left : C ⊆ C ∪ T) c'))) := fun i m => by
    rw [VM_own fun s hs => ⟨(deg_sh h (mem_sdiff.1 hs).1).1, (mem_sdiff.1 hs).2⟩]
    refine VM_ext (fun _ _ => Iff.rfl) (fun s hs _ b => ?_) (fun s hs b k => ?_) fun _ _ n => absurd rfl n
    · have hB : s ∈ sites (C ∪ T) := sites_mono subset_union_left hs
      by_cases w : s ∈ sh C T \ M₁
      · have a1 : eL true (mq (W ∪ sh C T \ M₁) (oE (sh C T \ M₁) o (i, m)) (rs (subset_union_left : C ⊆ C ∪ T) c)) s b = (decide (nb s b ∈ C) && (m ⟨s, w⟩).isSome) := by
          rw [eL_in true _ hs]; simp only [mq, if_pos (mem_union_right W w), oE, put_in w]
        rw [if_pos w, put_in w]; unfold qT; rw [a1]; cases decide (nb s b ∈ C) <;> simp
      · rw [if_neg w]
        unfold qT; rw [eL_in true _ hB, eL_in true _ hs]
        by_cases u : s ∈ W
        · simp only [mq, if_pos u, if_pos (mem_union_left (sh C T \ M₁) u), oE, put_out w]
          by_cases k : nb s b ∈ C <;> simp [k]
        · have u' : s ∉ W ∪ sh C T \ M₁ := fun q => (mem_union.1 q).elim u w
          simp only [mq, if_neg u, if_neg u', rs]
    · have hB : s ∈ sites (C ∪ T) := sites_mono subset_union_left hs
      rw [eL_in 0 _ hs]
      by_cases w : s ∈ sh C T \ M₁
      · rw [if_pos w, put_in w]; simp only [ms, if_pos (mem_union_right W w), oE, put_in w]
      · rw [if_neg w, eL_in 0 _ hB]
        by_cases u : s ∈ W
        · simp only [ms, if_pos u, if_pos (mem_union_left (sh C T \ M₁) u), oE, put_out w]
        · have u' : s ∉ W ∪ sh C T \ M₁ := fun q => (mem_union.1 q).elim u w
          simp only [ms, if_neg u, if_neg u', rs]
  have Y : ∀ i μ, yy C T M₁ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) (mq W (o i) c) (ms W (o i) c') μ = ∑ m : ↥(sh C T \ M₁) → Option (Fin 2),
      if μ = (fun s => put (sh C T \ M₁) (fun _ => none) m s.1) then
        (VM C M₁ (put (sh C T \ M₁) (fun _ => none) (flp m)) (qT C (eL true (mq W (o i) c))) (putE (sh C T \ M₁) (eL 0 (ms W (o i) c')) m) : ℂ) else 0 := fun i μ => by
    unfold yy; rw [Fintype.sum_unique]; simp only [one_mul]
  unfold Amp
  rw [Fintype.sum_prod_type]
  simp only [yr, Y, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' univ, if_pos (mem_univ _), V]
  simp only [xE]; ring

theorem g_eq (h : Disjoint C T) (hS : S = sh C T \ M₁) (o : ι → Label) (x : ι → ℂ) (v : All T → ℂ) (c : Ends (C ∪ T) → Bool) (c' : Ends (C ∪ T) → Fin 2) :
    (if DR C T M₁ W c c' then wO r (C ∪ T) T M₁ c else 0) * ‖∑ μ, v μ * yr C T M₁ W o x c c' μ‖ ^ 2 =
      uB r C T M₁ W (W ∪ S) c * FC r C (M₁ ∪ S) (W ∪ S) (oE S o) (xE T S x v) (rs (subset_union_left : C ⊆ C ∪ T) c) (rs (subset_union_left : C ⊆ C ∪ T) c') := by
  have sT : ∀ s, s ∈ S → s ∈ sites T := fun s hs => by rw [hS] at hs; exact (mem_inter.1 (mem_sdiff.1 hs).1).2
  have tA : Tied (M₁ ∪ S) (rs (subset_union_left : C ⊆ C ∪ T) c) (rs (subset_union_left : C ⊆ C ∪ T) c') ↔
      ∀ s : ↥(sites (C ∪ T)), s.1 ∉ sites T → s.1 ∉ M₁ → (∀ b, c (s, b) = true) ∧ c' (s, true) = c' (s, false) := by
    constructor
    · intro H s s1 s2
      have k : ∀ q : Site, q ∈ sites (C ∪ T) → q ∈ sites C ∨ q ∈ sites T := fun q hq => by rw [sites_union] at hq; exact mem_union.1 hq
      have sC : s.1 ∈ sites C := (k _ s.2).resolve_right s1
      exact H ⟨s.1, sC⟩ fun q => (mem_union.1 q).elim s2 fun q => s1 (sT _ q)
    · intro H s n
      have n1 : s.1 ∉ M₁ := fun q => n (mem_union_left _ q)
      exact H ⟨s.1, sites_mono subset_union_left s.2⟩ (fun q => n (mem_union_right _ (by rw [hS]; exact mem_sdiff.2 ⟨mem_inter.2 ⟨s.2, q⟩, n1⟩))) n1
  rw [amp_end h hS, ← wO_split (W' := W ∪ S) h (by rw [hS]; exact subset_union_right) c]
  unfold uB FC
  by_cases a : Tied (M₁ ∪ S) (rs (subset_union_left : C ⊆ C ∪ T) c) (rs (subset_union_left : C ⊆ C ∪ T) c')
  · by_cases b : ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ → s.1 ∉ W → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false
    · rw [if_pos (show DR C T M₁ W c c' from ⟨tA.1 a, b⟩), if_pos a, if_pos b]; ring
    · rw [if_neg (show ¬DR C T M₁ W c c' from fun q => b q.2), if_neg b]; ring
  · rw [if_neg (show ¬DR C T M₁ W c c' from fun q => a (tA.2 q.1)), if_neg a]; ring

theorem uB_congr {c d : Ends (C ∪ T) → Bool} (H : ∀ e : Ends (C ∪ T), pD C W' e.1.1 e.2 → c e = d e) : uB r C T M₁ W W' c = uB r C T M₁ W W' d := by
  unfold uB
  have k : (∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ → s.1 ∉ W → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false) ↔ ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ → s.1 ∉ W → ∀ b, nb s.1 b ∉ C ∪ T → d (s, b) = false :=
    forall_congr' fun s => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun b => forall_congr' fun h1 => by rw [H (s, b) fun q => h1 (mem_union_left _ q.1)]
  rw [if_congr k rfl rfl]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  by_cases q : pD C W' e.1.1 e.2
  · rw [if_pos q, if_pos q, H e q]
  · rw [if_neg q, if_neg q]

/-- steps inside `C` do not change the constant -/
theorem uB_N (h : Disjoint C T) (hN : ∀ s ∈ N, ∀ b, nb s b ∈ C) (c : Ends (C ∪ T) → Bool) : uB r C T (M₁ ∪ N) W W' c = uB r C T M₁ W W' c := by
  unfold uB
  have k : (∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ ∪ N → s.1 ∉ W → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false) ↔ ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ → s.1 ∉ W → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false :=
    ⟨fun H s s1 => H s (mem_union_left _ s1), fun H s s1 s2 b k => (mem_union.1 s1).elim (fun q => H s q s2 b k) fun q => absurd (mem_union_left _ (hN _ q b)) k⟩
  have w : ∀ s b, ow (M₁ ∪ N) T s b ↔ ow M₁ T s b := fun s b =>
    ⟨fun o => ⟨o.1, fun k => o.2 (mem_union_left _ k)⟩, fun o => ⟨o.1, fun k => (mem_union.1 k).elim o.2 fun q => absurd o.1 (not_site h.symm (hN _ q))⟩⟩
  rw [if_congr k rfl rfl]
  congr 1
  exact prod_congr rfl fun e _ => by rw [if_congr (w e.1.1 e.2) rfl rfl]

theorem uB_nonneg (hr : 0 < r) (c : Ends (C ∪ T) → Bool) : 0 ≤ uB r C T M₁ W W' c := by
  unfold uB
  refine mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun e _ => ?_)
  split_ifs <;> first | exact zero_le_one | exact hr.le

/-- **the functional after a loss** (proof of Lemma 4.1, l. 285: "sigma is an arbitrary positive form on the labels of `X`, which are the labels of `B' \ X` at the common steps"):
for one vector `v` on the labels of the lost window `T` the sum is `K` times a form of `C` that sees the END of `C` at the old steps `W` and at the open steps `S` to `T`.
`K` and the vector do not depend on the steps `N` that are cut inside `C`. -/
theorem end_raw (h : Disjoint C T) (hr : 0 < r) (M₀ W : Finset Site) (hS : S = sh C T \ (M₀ ∪ W)) (hO : ∀ s ∈ legs C, s ∈ M₀ ∪ (W ∪ S)) (o : ι → Label) (x : ι → ℂ) (v : All T → ℂ) :
    ∃ K, 0 ≤ K ∧ ∀ N : Finset Site, (∀ s ∈ N, ∀ b, nb s b ∈ C) →
      ∑ c, ∑ c', (if DR C T (M₀ ∪ W ∪ N) W c c' then wO r (C ∪ T) T (M₀ ∪ W ∪ N) c else 0) * ‖∑ μ, v μ * yr C T (M₀ ∪ W ∪ N) W o x c c' μ‖ ^ 2 =
        K * Zr r C (M₀ ∪ N) (W ∪ S) (oE S o) (xE T S x v) := by
  have sub : C ⊆ C ∪ T := subset_union_left
  obtain ⟨κ, κ0, hκ⟩ := res1 sub true
  obtain ⟨κ', κ0', hκ'⟩ := res1 sub (0 : Fin 2)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = ∑ c : Ends (C ∪ T) → Bool, ∑ _c' : Ends (C ∪ T) → Fin 2, uB r C T (M₀ ∪ W) W (W ∪ S) c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ q : Ends C → Bool, ∑ _σ : Ends C → Fin 2, uC r C (W ∪ S) q := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Fintype.card ((Ends (C ∪ T) → Bool) × (Ends (C ∪ T) → Fin 2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card ((Ends C → Bool) × (Ends C → Fin 2)) := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by rw [hU]; exact sum_nonneg fun c _ => sum_nonneg fun _ _ => uB_nonneg hr c
  have Q0 : 0 < Q := by rw [hQ]; exact uC_pos hr
  have A0 : 0 < A := by rw [hA]; exact_mod_cast Fintype.card_pos
  have D0 : 0 < D := by rw [hD]; exact_mod_cast Fintype.card_pos
  refine ⟨U * (κ * κ') * D / (A * Q), by positivity, fun N hN => ?_⟩
  have hS' : S = sh C T \ (M₀ ∪ W ∪ N) := by
    rw [hS]; ext s; rw [mem_sdiff, mem_sdiff, mem_union (s := M₀ ∪ W)]
    exact ⟨fun q => ⟨q.1, fun k => k.elim q.2 fun k => not_site h.symm (hN _ k) (mem_inter.1 q.1).2⟩, fun q => ⟨q.1, fun k => q.2 (Or.inl k)⟩⟩
  have e0 : M₀ ∪ W ∪ N ∪ S = M₀ ∪ N ∪ (W ∪ S) := by ext s; simp only [mem_union]; tauto
  have hO' : ∀ s ∈ legs C, s ∈ M₀ ∪ N ∪ (W ∪ S) := fun s hs => (mem_union.1 (hO s hs)).elim (fun q => mem_union_left _ (mem_union_left _ q)) fun q => mem_union_right _ q
  obtain ⟨F, hF⟩ : ∃ F : (Ends C → Bool) → (Ends C → Fin 2) → ℝ, F = FC r C (M₀ ∪ N ∪ (W ∪ S)) (W ∪ S) (oE S o) (xE T S x v) := ⟨_, rfl⟩
  have L : ∑ c, ∑ c', (if DR C T (M₀ ∪ W ∪ N) W c c' then wO r (C ∪ T) T (M₀ ∪ W ∪ N) c else 0) * ‖∑ μ, v μ * yr C T (M₀ ∪ W ∪ N) W o x c c' μ‖ ^ 2 =
      ∑ c, ∑ c', uB r C T (M₀ ∪ W) W (W ∪ S) c * F (rs sub c) (rs sub c') := sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by
    rw [g_eq h hS', uB_N h hN, e0, hF]
  have G : A * ∑ c, ∑ c', uB r C T (M₀ ∪ W) W (W ∪ S) c * F (rs sub c) (rs sub c') = U * ∑ c, ∑ c', F (rs sub c) (rs sub c') := by
    rw [hA, hU]
    exact indep (fun e : Ends (C ∪ T) => pD C (W ∪ S) e.1.1 e.2) (fun c _ => uB r C T (M₀ ∪ W) W (W ∪ S) c) (fun c c' => F (rs sub c) (rs sub c'))
      (fun _ _ _ _ H => uB_congr fun e p => (H e p).1) fun _ _ _ _ H => by
        rw [hF]; exact FC_congr hO' subset_union_right fun e p => H (⟨e.1.1, sites_mono sub e.1.2⟩, e.2) p
  have R : ∑ c, ∑ c', F (rs sub c) (rs sub c') = κ * κ' * ∑ a, ∑ a', F a a' := by
    calc _ = ∑ c, κ' * ∑ a', F (rs sub c) a' := sum_congr rfl fun c _ => hκ' (F (rs sub c))
      _ = κ' * ∑ c, ∑ a', F (rs sub c) a' := by rw [mul_sum]
      _ = κ' * (κ * ∑ a, ∑ a', F a a') := by rw [hκ fun a => ∑ a', F a a']
      _ = _ := by ring
  have Z := Zr_prod (r := r) hO' (oE S o) (xE T S x v)
  rw [← hQ, ← hD, ← hF] at Z
  rw [R] at G
  rw [L, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination Q * G - U * (κ * κ') * Z
end
#print axioms end_raw
end KagomeGap.Kagome
