import KagomeGap.RawForm

/-! **The step bound and the closed form for functionals that see the end of `B`**: `Z_step` of CutBound.lean and `closed_form` of Shut.lean with `Zr` in place of `Zg`. New premise: the part `T` has no side in `W`. -/

namespace KagomeGap.Kagome
open Finset

/-- `Zr` as a function of all steps with own labels, `M₁ = M ∪ W` -/
noncomputable def Zq {ι : Type*} [Fintype ι] (r : ℝ) (B : Finset Tri) (M₁ W : Finset Site) (o : ι → Label) (x : ι → ℂ) : ℝ :=
  ∑ q : Ends B → Bool, ∑ σ : Ends B → Fin 2, if Tied M₁ q σ then
    wgt r q * ‖∑ i, x i * (VM B M₁ (fun _ => none) (eL true (mq W (o i) q)) (eL 0 (ms W (o i) σ)) : ℂ)‖ ^ 2 else 0
theorem Zr_Zq {ι : Type*} [Fintype ι] (r : ℝ) (B : Finset Tri) (M W : Finset Site) (o : ι → Label) (x : ι → ℂ) : Zr r B M W o x = Zq r B (M ∪ W) W o x := rfl

/-- **Lemma 3.3 (ii)**, proof of `Zg_split` word for word -/
theorem Zq_split {R : Finset Tri} {ι : Type*} [Fintype ι] {o : ι → Label} {r : ℝ} (hr : 0 ≤ r) {M W : Finset Site} (hW : W ⊆ M) {e : Site} (he : e ∈ sites R) (hM : e ∉ M) (hd : deg R e = 2) (x : ι → ℂ) :
    r / 2 * Zq r R M W o x ≤ Zq r R (insert e M) W o x := by
  obtain ⟨up, hup⟩ : ∃ up : Bool → (↥(sites R) × Bool → Bool) → (↥(sites R) × Bool → Bool), ∀ β q p, up β q p =
    if p.1.1 = e then decide (p.2 = β) else q p := ⟨_, fun _ _ _ => rfl⟩
  have u0 : ∀ l β q, mq W (o l) (up β q) = up β (mq W (o l) q) := fun l β q => by
    funext p
    by_cases n : p.1.1 = e
    · have k : p.1.1 ∉ W := fun k => hM (hW (n ▸ k))
      unfold mq; rw [if_neg k, hup, hup, if_pos n, if_pos n]
    · rw [hup, if_neg n]; unfold mq; rw [hup, if_neg n]
  have u1 : ∀ l β q, eL true (mq W (o l) (up β q)) = setQ (eL true (mq W (o l) q)) e β := fun l β q => by
    rw [u0]
    funext s b
    by_cases hs : s ∈ sites R
    · simp only [eL, hs, dif_pos, hup, setQ]
    · have : s ≠ e := fun h => hs (h ▸ he)
      simp [eL, hs, setQ, this]
  have u2 : ∀ β q σ, Tied M q σ → Tied (insert e M) (up β q) σ := fun β q σ h s hs => by
    have a : s.1 ≠ e := fun h => hs (h ▸ mem_insert_self _ _)
    have b := h s fun h => hs (mem_insert_of_mem h)
    exact ⟨fun b' => by rw [hup, if_neg a]; exact b.1 b', b.2⟩
  have u3 : ∀ β q σ, Tied M q σ → wgt r (up β q) = r * wgt r q := fun β q σ h => by
    have a : ∀ p : ↥(sites R) × Bool, (if up β q p then (1 : ℝ) else r) = (if p = (⟨e, he⟩, !β) then r else 1) * if q p then 1 else r := by
      rintro ⟨s, b⟩
      rw [hup]
      by_cases n : s.1 = e
      · have hs : s = ⟨e, he⟩ := Subtype.ext n
        have := (h s (n ▸ hM)).1 b
        rw [if_pos n, this]; subst hs
        cases β <;> cases b <;> simp
      · rw [if_neg n, if_neg fun q => n (congrArg Subtype.val (congrArg Prod.fst q)), one_mul]
    unfold wgt
    rw [prod_congr rfl fun p _ => a p, prod_mul_distrib, Finset.prod_ite_eq' univ _ fun _ => r, if_pos (mem_univ _)]
  unfold Zq
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun q σ => if Tied (insert e M) q σ then _ else (0 : ℝ)), mul_sum]
  refine sum_le_sum fun σ _ => ?_
  obtain ⟨T, hT⟩ : ∃ T : (↥(sites R) × Bool → Bool) → ℝ, ∀ q, T q = if Tied (insert e M) q σ then
    wgt r q * ‖∑ l, x l * (VM R (insert e M) (fun _ => none) (eL true (mq W (o l) q)) (eL 0 (ms W (o l) σ)) : ℂ)‖ ^ 2 else 0 := ⟨_, fun _ => rfl⟩
  have T0 : ∀ q, 0 ≤ T q := fun q => by
    rw [hT]; split_ifs
    · exact mul_nonneg (wgt_nonneg hr q) (sq_nonneg _)
    · exact le_rfl
  rw [← sum_congr rfl fun q _ => hT q]
  have s1 : ∀ q, r / 2 * (if Tied M q σ then wgt r q * ‖∑ l, x l * (VM R M (fun _ => none) (eL true (mq W (o l) q)) (eL 0 (ms W (o l) σ)) : ℂ)‖ ^ 2 else 0) ≤
      if Tied M q σ then T (up true q) + T (up false q) else 0 := fun q => by
    by_cases h : Tied M q σ
    · rw [if_pos h, if_pos h, hT, hT, if_pos (u2 _ _ _ h), if_pos (u2 _ _ _ h), u3 _ _ _ h, u3 _ _ _ h]
      simp only [u1]
      have e1 : ∑ l, x l * (VM R M (fun _ => none) (eL true (mq W (o l) q)) (eL 0 (ms W (o l) σ)) : ℂ) =
          ∑ l, x l * (VM R (insert e M) (fun _ => none) (setQ (eL true (mq W (o l) q)) e true) (eL 0 (ms W (o l) σ)) : ℂ) +
          ∑ l, x l * (VM R (insert e M) (fun _ => none) (setQ (eL true (mq W (o l) q)) e false) (eL 0 (ms W (o l) σ)) : ℂ) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [VM_split he hM hd]; push_cast; ring
      rw [e1]
      set a := ∑ l, x l * (VM R (insert e M) (fun _ => none) (setQ (eL true (mq W (o l) q)) e true) (eL 0 (ms W (o l) σ)) : ℂ)
      set b := ∑ l, x l * (VM R (insert e M) (fun _ => none) (setQ (eL true (mq W (o l) q)) e false) (eL 0 (ms W (o l) σ)) : ℂ)
      have n : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        have t := norm_add_le a b
        have t0 := norm_nonneg (a + b)
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      have w := mul_nonneg hr (wgt_nonneg hr q)
      have := mul_le_mul_of_nonneg_left n w
      linarith
    · rw [if_neg h, if_neg h, mul_zero]
  rw [mul_sum]
  refine (sum_le_sum fun q _ => s1 q).trans ?_
  have inj : Set.InjOn (fun p : Bool × (↥(sites R) × Bool → Bool) => up p.1 p.2)
      ((univ : Finset Bool) ×ˢ univ.filter fun q => Tied M q σ : Finset _) := by
    rintro ⟨β, q⟩ h ⟨β', q'⟩ h' E
    have t := (mem_filter.1 (mem_product.1 h).2).2
    have t' := (mem_filter.1 (mem_product.1 h').2).2
    have E' : ∀ p, up β q p = up β' q' p := fun p => congrFun E p
    have b : β = β' := by
      have := E' (⟨e, he⟩, β)
      rw [hup, hup, if_pos rfl, if_pos rfl] at this
      simpa using this
    subst b
    refine Prod.ext rfl (funext fun p => ?_)
    by_cases n : p.1.1 = e
    · have a := (t p.1 (n ▸ hM)).1 p.2
      have a' := (t' p.1 (n ▸ hM)).1 p.2
      exact a.trans a'.symm
    · have := E' p
      rwa [hup, hup, if_neg n, if_neg n] at this
  calc ∑ q, (if Tied M q σ then T (up true q) + T (up false q) else 0)
      = ∑ p ∈ (univ : Finset Bool) ×ˢ univ.filter (fun q => Tied M q σ), T (up p.1 p.2) := by
        rw [sum_product, Fintype.sum_bool, ← sum_add_distrib, sum_filter]
    _ = ∑ q ∈ ((univ : Finset Bool) ×ˢ univ.filter (fun q => Tied M q σ)).image (fun p => up p.1 p.2), T q := (sum_image inj).symm
    _ ≤ ∑ q, T q := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => T0 q

theorem Zr_splits {R : Finset Tri} {ι : Type*} [Fintype ι] {o : ι → Label} {r : ℝ} (hr : 0 ≤ r) {M₀ W : Finset Site} (x : ι → ℂ) (N : Finset Site)
    (hN : ∀ s ∈ N, s ∈ sites R ∧ deg R s = 2 ∧ s ∉ M₀ ∪ W) : (r / 2) ^ N.card * Zr r R M₀ W o x ≤ Zr r R (M₀ ∪ N) W o x := by
  induction N using Finset.induction_on with
  | empty => simp
  | insert e N he ih =>
    have a := ih fun s hs => hN s (mem_insert_of_mem hs)
    obtain ⟨h1, h2, h3⟩ := hN e (mem_insert_self _ _)
    have n : e ∉ M₀ ∪ N ∪ W := fun q => by
      rcases mem_union.1 q with q | q
      · exact (mem_union.1 q).elim (fun k => h3 (mem_union_left _ k)) he
      · exact h3 (mem_union_right _ q)
    have b := Zq_split (o := o) hr (M := M₀ ∪ N ∪ W) (W := W) subset_union_right h1 n h2 x
    rw [card_insert_of_notMem he, pow_succ, union_insert, Zr_Zq r R (insert e (M₀ ∪ N)), insert_union]
    calc _ = r / 2 * ((r / 2) ^ N.card * Zr r R M₀ W o x) := by ring
      _ ≤ r / 2 * Zr r R (M₀ ∪ N) W o x := mul_le_mul_of_nonneg_left a (by positivity)
      _ ≤ _ := b

/-- **one more cut step**: `T` contains the step `e`, one leg of `T` is cut, `T` has no side in `W` -/
theorem Z_step_raw {C T : Finset Tri} (h : Disjoint C T) {C₀ r : ℝ} (hr : 0 < r) (hC : 0 ≤ C₀) (hT : InjC C₀ T) {ι : Type*} [Fintype ι] {o : ι → Label} {M W : Finset Site}
    (hW : ∀ s ∈ W, s ∉ sites T) {e : Site} (he : ∀ b, nb e b ∈ T) (alt : ∃ s ∈ M, s ∈ legs T) (x : ι → ℂ) :
    Zr r (C ∪ T) (insert e M) W o x ≤ HH r C₀ T.card (sites T).card * (1 + 2 / r) ^ (sites T).card * Zr r (C ∪ T) M W o x := by
  obtain ⟨M₀, h0⟩ : ∃ M₀, M₀ = M.filter fun s => ¬∀ b, nb s b ∈ T := ⟨_, rfl⟩
  obtain ⟨N, h1⟩ : ∃ N, N = M.filter fun s => ∀ b, nb s b ∈ T := ⟨_, rfl⟩
  have MU : M = M₀ ∪ N := by rw [h0, h1, union_comm]; exact (filter_union_filter_not_eq _ _).symm
  have sub0 : ∀ s ∈ M₀, s ∈ M ∧ ¬∀ b, nb s b ∈ T := fun s hs => by rw [h0] at hs; exact mem_filter.1 hs
  have subN : ∀ s ∈ N, s ∈ M ∧ ∀ b, nb s b ∈ T := fun s hs => by rw [h1] at hs; exact mem_filter.1 hs
  have inT : ∀ s, (∀ b, nb s b ∈ T) → s ∈ sites T := fun s k => mem_sites'.2 (Or.inl (k _))
  have ni : ∀ s ∈ M₀ ∪ W, ¬∀ b, nb s b ∈ T := fun s hs => (mem_union.1 hs).elim (fun k => (sub0 s k).2) fun k q => hW s k (inT s q)
  obtain ⟨w, y, w0, y1, lo⟩ := loc_raw h M₀ W hW o hr.le x
  have e1 : insert e M = M₀ ∪ insert e N := by rw [MU, union_insert]
  have e2 := lo (insert e N) fun s hs => by
    rcases mem_insert.1 hs with q | q
    · rw [q]; exact he
    · exact (subN s q).2
  have e3 := lo ∅ fun s hs => absurd hs (notMem_empty s)
  rw [union_empty, union_empty] at e3
  have par : ∀ k μ, y k μ ≠ 0 → ∃ m : ↥(legs T ∩ (M₀ ∪ W)) → Option (Fin 2), Good T (put _ (ex μ) m) := fun k μ hy => by
    obtain ⟨s, s1, s2⟩ := alt
    have sK : s ∈ legs T ∩ (M₀ ∪ W) := mem_inter.2 ⟨s2, mem_union_left _ (by rw [h0]; exact mem_filter.2 ⟨s1, fun q => not_leg q s2⟩)⟩
    have a : put (legs T ∩ (M₀ ∪ W)) (ex μ) (fun _ => some 0) s ≠ none := by rw [put_in sK]; exact Option.some_ne_none _
    rcases one_leg s2 _ a with g | g
    · exact ⟨_, g⟩
    · refine ⟨fun q => if q.1 = s then none else some 0, ?_⟩
      have e : put (legs T ∩ (M₀ ∪ W)) (ex μ) (fun q => if q.1 = s then none else some 0) = Function.update (put (legs T ∩ (M₀ ∪ W)) (ex μ) fun _ => some 0) s none := by
        funext q
        rcases eq_or_ne q s with rfl | n
        · rw [put_in sK, Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne n]
          by_cases hs : q ∈ legs T ∩ (M₀ ∪ W)
          · rw [put_in hs, put_in hs, if_neg n]
          · rw [put_out hs, put_out hs]
      rw [e]; exact g
  have up : Zr r (C ∪ T) (insert e M) W o x ≤ HH r C₀ T.card (sites T).card * Zr r (C ∪ T) M₀ W o x := by
    rw [e1, e2, e3, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (ZT_bound hr hC hT ni (y1 k) (par k) (M₀ ∪ W ∪ insert e N)) (w0 k)
    linarith
  have Z0 : 0 ≤ Zr r (C ∪ T) M₀ W o x := Zr_nonneg hr.le _ _ _ _ _
  have low : (r / 2) ^ N.card * Zr r (C ∪ T) M₀ W o x ≤ Zr r (C ∪ T) M W o x := by
    have := Zr_splits (R := C ∪ T) (o := o) hr.le (M₀ := M₀) (W := W) x N fun s hs => by
      have k := (subN s hs).2
      refine ⟨mem_sites'.2 (Or.inl (mem_union_right _ (k _))), ?_, fun q => ni s q k⟩
      rw [deg_eq, if_pos (mem_union_right _ (k true)), if_pos (mem_union_right _ (k false))]
    rwa [← MU] at this
  have cN : N.card ≤ (sites T).card := card_le_card fun s hs => inT s (subN s hs).2
  have p2 : 0 < 2 / r := by positivity
  have g : Zr r (C ∪ T) M₀ W o x ≤ (1 + 2 / r) ^ (sites T).card * Zr r (C ∪ T) M W o x := by
    have p : 0 < (r / 2) ^ N.card := by positivity
    have q : 1 ≤ (1 + 2 / r) ^ (sites T).card * (r / 2) ^ N.card := by
      have a : (1 : ℝ) ≤ (1 + 2 / r) ^ N.card * (r / 2) ^ N.card := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        have : (1 + 2 / r) * (r / 2) = r / 2 + 1 := by field_simp
        rw [this]; linarith [hr]
      exact a.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) cN) p.le)
    calc _ ≤ ((1 + 2 / r) ^ (sites T).card * (r / 2) ^ N.card) * Zr r (C ∪ T) M₀ W o x := le_mul_of_one_le_left Z0 q
      _ = (1 + 2 / r) ^ (sites T).card * ((r / 2) ^ N.card * Zr r (C ∪ T) M₀ W o x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)
  calc _ ≤ HH r C₀ T.card (sites T).card * Zr r (C ∪ T) M₀ W o x := up
    _ ≤ HH r C₀ T.card (sites T).card * ((1 + 2 / r) ^ (sites T).card * Zr r (C ∪ T) M W o x) := mul_le_mul_of_nonneg_left g (HH_nonneg hr _ _ _)
    _ = _ := by ring

/-- all legs of `I` are cut: the form of `I` is one number, for `e` cut or not -/
theorem closed_form_raw {B I : Finset Tri} (hI : I ⊆ B) {M W : Finset Site} (hW : ∀ s ∈ W, s ∉ sites I) (hleg : ∀ s ∈ legs I, s ∈ M) {e : Site} (he : ∀ b, nb e b ∈ I) {r : ℝ} (hr : 0 ≤ r)
    {ι : Type*} [Fintype ι] (o : ι → Label) (x : ι → ℂ) :
    ∃ A, Zr r B M W o x = A * ZT r I (M ∪ W) (fun μ => if μ = fun _ => none then 1 else 0) ∧ Zr r B (insert e M) W o x = A * ZT r I (insert e (M ∪ W)) (fun μ => if μ = fun _ => none then 1 else 0) := by
  obtain ⟨C, hB, d⟩ : ∃ C, C ∪ I = B ∧ Disjoint C I := ⟨B \ I, sdiff_union_of_subset hI, sdiff_disjoint⟩
  subst hB
  obtain ⟨w, y, -, y1, lo⟩ := loc_raw d M W hW o hr x
  have z : ∀ k μ, μ ≠ (fun _ => none) → y k μ = 0 := fun k μ n => by
    by_contra q
    exact n (funext fun s => y1 k μ q s (mem_union_left _ (hleg s.1 s.2)))
  have one : ∀ k M', ZT r I M' (y k) = ‖y k fun _ => none‖ ^ 2 * ZT r I M' (fun μ => if μ = fun _ => none then 1 else 0) := fun k M' => by
    unfold ZT; rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have a : ∀ f : All I → ℂ, ∑ μ, y k μ * f μ = (y k fun _ => none) * f fun _ => none := fun f =>
      Finset.sum_eq_single _ (fun μ _ n => by rw [z k μ n, zero_mul]) fun n => absurd (mem_univ _) n
    have b : ∀ f : All I → ℂ, ∑ μ, (if μ = (fun _ => none) then (1 : ℂ) else 0) * f μ = f fun _ => none := fun f => by
      simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' univ, if_pos (mem_univ _)]
    rw [a, b]
    split_ifs
    · rw [norm_mul]; ring
    · rw [mul_zero]
  have gen : ∀ N : Finset Site, (∀ s ∈ N, ∀ b, nb s b ∈ I) → Zr r (C ∪ I) (M ∪ N) W o x = (∑ k, w k * ‖y k fun _ => none‖ ^ 2) * ZT r I (M ∪ W ∪ N) (fun μ => if μ = fun _ => none then 1 else 0) := fun N hN => by
    rw [lo N hN, sum_mul]
    exact sum_congr rfl fun k _ => by rw [one]; ring
  have ins : ∀ M : Finset Site, M ∪ {e} = insert e M := fun M => by rw [union_comm, ← insert_eq]
  refine ⟨∑ k, w k * ‖y k fun _ => none‖ ^ 2, ?_, ?_⟩
  · have := gen ∅ fun s hs => absurd hs (notMem_empty s)
    rwa [union_empty, union_empty] at this
  · have := gen {e} fun s hs => by rw [mem_singleton.1 hs]; exact he
    rwa [ins, ins] at this
#print axioms Z_step_raw
#print axioms closed_form_raw
end KagomeGap.Kagome
