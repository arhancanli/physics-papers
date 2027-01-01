import KagomeGap.Loc
import KagomeGap.Cut

/-! **Lemma 3.3 (iii) for any cut steps**: `Z_step`: if a union `T` of triangles has an injective `V_T`, contains both triangles at `e` and has a leg that is cut
(or: everything that is cut lies inside `T` and the labels have the right parity), then `Z(M + e) ≤ const · Z(M)`, the constant depends only on the constant of
the left inverse and on the size of `T`. No matrix of 729 labels is used. -/

namespace KagomeGap.Kagome
open Finset

/-- **Lemma 3.3 (ii)** for any family of labels: the proof of `Z_split` word for word -/
theorem Zg_split {R : Finset Tri} {ι : Type*} [Fintype ι] {L : ι → Label} {r : ℝ} (hr : 0 ≤ r) {M : Finset Site} {e : Site} (he : e ∈ sites R) (hM : e ∉ M) (hd : deg R e = 2) (x : ι → ℂ) :
    r / 2 * Zg r R M L x ≤ Zg r R (insert e M) L x := by
  obtain ⟨up, hup⟩ : ∃ up : Bool → (↥(sites R) × Bool → Bool) → (↥(sites R) × Bool → Bool), ∀ β q p, up β q p =
    if p.1.1 = e then decide (p.2 = β) else q p := ⟨_, fun _ _ _ => rfl⟩
  have u1 : ∀ β q, eL true (up β q) = setQ (eL true q) e β := fun β q => by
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
  unfold Zg
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun q σ => if Tied (insert e M) q σ then _ else (0 : ℝ)), mul_sum]
  refine sum_le_sum fun σ _ => ?_
  obtain ⟨T, hT⟩ : ∃ T : (↥(sites R) × Bool → Bool) → ℝ, ∀ q, T q = if Tied (insert e M) q σ then
    wgt r q * ‖∑ l, x l * (VM R (insert e M) (L l) (eL true q) (eL 0 σ) : ℂ)‖ ^ 2 else 0 := ⟨_, fun _ => rfl⟩
  have T0 : ∀ q, 0 ≤ T q := fun q => by
    rw [hT]; split_ifs
    · exact mul_nonneg (wgt_nonneg hr q) (sq_nonneg _)
    · exact le_rfl
  rw [← sum_congr rfl fun q _ => hT q]
  have s1 : ∀ q, r / 2 * (if Tied M q σ then wgt r q * ‖∑ l, x l * (VM R M (L l) (eL true q) (eL 0 σ) : ℂ)‖ ^ 2 else 0) ≤
      if Tied M q σ then T (up true q) + T (up false q) else 0 := fun q => by
    by_cases h : Tied M q σ
    · rw [if_pos h, if_pos h, hT, hT, if_pos (u2 _ _ _ h), if_pos (u2 _ _ _ h), u3 _ _ _ h, u3 _ _ _ h, u1, u1]
      have e1 : ∑ l, x l * (VM R M (L l) (eL true q) (eL 0 σ) : ℂ) =
          ∑ l, x l * (VM R (insert e M) (L l) (setQ (eL true q) e true) (eL 0 σ) : ℂ) +
          ∑ l, x l * (VM R (insert e M) (L l) (setQ (eL true q) e false) (eL 0 σ) : ℂ) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [VM_split he hM hd]; push_cast; ring
      rw [e1]
      set a := ∑ l, x l * (VM R (insert e M) (L l) (setQ (eL true q) e true) (eL 0 σ) : ℂ)
      set b := ∑ l, x l * (VM R (insert e M) (L l) (setQ (eL true q) e false) (eL 0 σ) : ℂ)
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


theorem Zg_splits {R : Finset Tri} {ι : Type*} [Fintype ι] {L : ι → Label} {r : ℝ} (hr : 0 ≤ r) {M₀ : Finset Site} (x : ι → ℂ) (N : Finset Site)
    (hN : ∀ s ∈ N, s ∈ sites R ∧ deg R s = 2 ∧ s ∉ M₀) : (r / 2) ^ N.card * Zg r R M₀ L x ≤ Zg r R (M₀ ∪ N) L x := by
  induction N using Finset.induction_on with
  | empty => simp
  | insert e N he ih =>
    have a := ih fun s hs => hN s (mem_insert_of_mem hs)
    obtain ⟨h1, h2, h3⟩ := hN e (mem_insert_self _ _)
    have b := Zg_split (L := L) hr h1 (M := M₀ ∪ N) (fun q => (mem_union.1 q).elim h3 he) h2 x
    rw [card_insert_of_notMem he, pow_succ, union_insert]
    calc _ = r / 2 * ((r / 2) ^ N.card * Zg r R M₀ L x) := by ring
      _ ≤ r / 2 * Zg r R (M₀ ∪ N) L x := mul_le_mul_of_nonneg_left a (by positivity)
      _ ≤ _ := b

section
variable {T : Finset Tri} {M : Finset Site}

/-- a form with closed legs, nothing cut inside, is `V_T` with a label at the closed legs -/
theorem V_closed (ni : ∀ s ∈ M, ¬∀ b, nb s b ∈ T) {μ : All T} (hμ : ∀ s : ↥(legs T), s.1 ∈ M → μ s = none) (m : ↥(legs T ∩ M) → Option (Fin 2))
    (ω : ↥(sites T) → Fin 2) (hm : ∀ s : ↥(legs T ∩ M), m s = none ∨ m s = some (ext ω s.1)) :
    V T (put (legs T ∩ M) (ex μ) m) (ext ω) =
      VM T M (ex μ) (qT T (eL true fun e : Ends T => if h : e.1.1 ∈ legs T ∩ M then (m ⟨e.1.1, h⟩).isNone else true)) (eL 0 fun e : Ends T => ω e.1) := by
  have eσ : (eL (R := T) (0 : Fin 2) fun e : Ends T => ω e.1) = fun s _ => ext ω s := rfl
  rw [eσ, V_sum, VM_sum]
  refine sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  refine (okcov c _ _).trans (Iff.trans ?_ (okM M c (ex μ) _ fun s _ => ext ω s).symm)
  refine forall₂_congr fun s hs => ?_
  beta_reduce
  by_cases hM : s ∈ M
  · obtain ⟨b₀, h1, h2⟩ : ∃ b₀, nb s b₀ ∈ T ∧ nb s (!b₀) ∉ T := by
      have n := ni s hM
      rw [bool2 true] at n
      rcases mem_sites'.1 hs with k | k
      · exact ⟨true, k, fun q => n ⟨k, q⟩⟩
      · exact ⟨false, k, fun q => n ⟨q, k⟩⟩
    have d : deg T s = 1 := by
      rw [deg_eq]; cases b₀
      · have h2' : nb s true ∉ T := h2
        rw [if_pos h1, if_neg h2']
      · have h2' : nb s false ∉ T := h2
        rw [if_pos h1, if_neg h2']
    have hl : s ∈ legs T := mem_filter.2 ⟨hs, d⟩
    have hK : s ∈ legs T ∩ M := mem_inter.2 ⟨hl, hM⟩
    have n0 : ex μ s = none := (put_in hl).trans (hμ ⟨s, hl⟩ hM)
    rw [if_pos hM, put_in hK, n0, bool2 b₀, usedEnd_off c h2, one_end c h2, d]
    have q0 : qT T (eL true fun e : Ends T => if h : e.1.1 ∈ legs T ∩ M then (m ⟨e.1.1, h⟩).isNone else true) s (!b₀) = false := by simp [qT, h2]
    have q1 : qT T (eL true fun e : Ends T => if h : e.1.1 ∈ legs T ∩ M then (m ⟨e.1.1, h⟩).isNone else true) s b₀ = (m ⟨s, hK⟩).isNone := by
      unfold qT; rw [eL_in true _ hs]; simp only [dif_pos hK, h1, decide_true, Bool.and_true]
    rw [q0, q1]
    have := hm ⟨s, hK⟩
    rcases e : m ⟨s, hK⟩ with _ | i
    · simp
    · rw [e] at this; simp at this; simp [this]
  · rw [if_neg hM, put_out fun q => hM (mem_inter.1 q).2]

theorem wT_low {r : ℝ} (hr : 0 < r) (q : Ends T → Bool) : min 1 r ^ Fintype.card (Ends T) ≤ wT r T M q := by
  have : min 1 r ^ Fintype.card (Ends T) = ∏ _e : Ends T, min 1 r := by rw [prod_const, card_univ]
  rw [this]
  refine prod_mono01 _ _ _ (fun _ => (lt_min one_pos hr).le) fun e => ?_
  split_ifs <;> first | exact min_le_left _ _ | exact min_le_right _ _
theorem wT_up {r : ℝ} (hr : 0 < r) (q : Ends T → Bool) : wT r T M q ≤ (1 + r) ^ Fintype.card (Ends T) := by
  have : (1 + r) ^ Fintype.card (Ends T) = ∏ _e : Ends T, (1 + r) := by rw [prod_const, card_univ]
  rw [this]
  exact prod_mono01 _ _ _ (fun _ => by split_ifs <;> first | exact zero_le_one | exact hr.le) fun e => by split_ifs <;> linarith

theorem ZT_low {r : ℝ} (hr : 0 < r) (ni : ∀ s ∈ M, ¬∀ b, nb s b ∈ T) {v : All T → ℂ} (sup : ∀ μ, v μ ≠ 0 → ∀ s : ↥(legs T), s.1 ∈ M → μ s = none)
    (m : ↥(legs T ∩ M) → Option (Fin 2)) :
    min 1 r ^ Fintype.card (Ends T) * ∑ ω : ↥(sites T) → Fin 2, ‖∑ μ, v μ * (V T (put (legs T ∩ M) (ex μ) m) (ext ω) : ℂ)‖ ^ 2 ≤ ZT r T M v := by
  obtain ⟨q, hq⟩ : ∃ q : Ends T → Bool, q = fun e : Ends T => if h : e.1.1 ∈ legs T ∩ M then (m ⟨e.1.1, h⟩).isNone else true := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (Ends T → Bool) → (Ends T → Fin 2) → ℝ, ∀ q σ, G q σ = if Tied M q σ then
    wT r T M q * ‖∑ μ, v μ * (VM T M (ex μ) (qT T (eL true q)) (eL 0 σ) : ℂ)‖ ^ 2 else 0 := ⟨_, fun _ _ => rfl⟩
  have G0 : ∀ q σ, 0 ≤ G q σ := fun q σ => by
    rw [hG]; split_ifs
    · exact mul_nonneg (le_trans (by have := lt_min one_pos hr; positivity) (wT_low hr q)) (sq_nonneg _)
    · exact le_rfl
  have one : ∀ ω : ↥(sites T) → Fin 2, min 1 r ^ Fintype.card (Ends T) * ‖∑ μ, v μ * (V T (put (legs T ∩ M) (ex μ) m) (ext ω) : ℂ)‖ ^ 2 ≤ G q fun e => ω e.1 := by
    intro ω
    by_cases hm : ∀ s : ↥(legs T ∩ M), m s = none ∨ m s = some (ext ω s.1)
    · rw [hG, if_pos]
      · refine mul_le_mul (wT_low hr q) (le_of_eq ?_) (sq_nonneg _) (le_trans (by have := lt_min one_pos hr; positivity) (wT_low hr q))
        congr 2
        refine sum_congr rfl fun μ _ => ?_
        by_cases z : v μ = 0
        · rw [z, zero_mul, zero_mul]
        · rw [V_closed ni (sup μ z) m ω hm, hq]
      · intro s hs
        refine ⟨fun b => ?_, rfl⟩
        rw [hq]; exact dif_neg fun k => hs (mem_inter.1 k).2
    · have z : ∀ μ : All T, V T (put (legs T ∩ M) (ex μ) m) (ext ω) = 0 := fun μ => by
        refine V_ok fun o => hm fun s => ?_
        have this : put (legs T ∩ M) (ex μ) m s.1 = none ∨ put (legs T ∩ M) (ex μ) m s.1 = some (ext ω s.1) := o s.1 (mem_inter.1 s.2).1
        rwa [put_in s.2] at this
      simp only [z]; simpa using G0 _ _
  have inj : Set.InjOn (fun (ω : ↥(sites T) → Fin 2) (e : Ends T) => ω e.1) ((univ : Finset (↥(sites T) → Fin 2)) : Set (↥(sites T) → Fin 2)) := fun ω _ ω' _ h => funext fun s => congrFun h (s, true)
  rw [mul_sum]
  calc _ ≤ ∑ ω : ↥(sites T) → Fin 2, G q fun e => ω e.1 := sum_le_sum fun ω _ => one ω
    _ = ∑ σ ∈ (univ : Finset (↥(sites T) → Fin 2)).image (fun ω (e : Ends T) => ω e.1), G q σ := (sum_image inj).symm
    _ ≤ ∑ σ, G q σ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => G0 _ _
    _ ≤ ∑ q, ∑ σ, G q σ := single_le_sum (f := fun q => ∑ σ, G q σ) (fun q _ => sum_nonneg fun σ _ => G0 q σ) (mem_univ q)
    _ = ZT r T M v := sum_congr rfl fun q _ => sum_congr rfl fun σ _ => hG q σ

theorem ZT_up {r : ℝ} (hr : 0 < r) (v : All T → ℂ) : ZT r T M v ≤
    Fintype.card (Ends T → Bool) * (Fintype.card (Ends T → Fin 2) * ((1 + r) ^ Fintype.card (Ends T) * (4 ^ T.card * ∑ μ, ‖v μ‖) ^ 2)) := by
  have one : ∀ (q : Ends T → Bool) (σ : Ends T → Fin 2), (if Tied M q σ then wT r T M q * ‖∑ μ, v μ * (VM T M (ex μ) (qT T (eL true q)) (eL 0 σ) : ℂ)‖ ^ 2 else 0) ≤
      (1 + r) ^ Fintype.card (Ends T) * (4 ^ T.card * ∑ μ, ‖v μ‖) ^ 2 := fun q σ => by
    split_ifs
    · refine mul_le_mul (wT_up hr q) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _) (by positivity)
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun μ _ => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (VM_le _ _ _ _ _) (norm_nonneg _)
    · positivity
  unfold ZT
  refine (sum_le_sum fun q _ => sum_le_sum fun σ _ => one q σ).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]
end

/-- the constant; `t` triangles, `s` sites -/
noncomputable def HH (r C₀ : ℝ) (t s : ℕ) : ℝ :=
  2 ^ (s * 2) * (2 ^ (s * 2) * ((1 + r) ^ (s * 2) * (4 ^ t * (3 ^ s * √(C₀ * (min 1 r ^ (s * 2))⁻¹))) ^ 2))
theorem HH_nonneg {r : ℝ} (hr : 0 < r) (C₀ : ℝ) (t s : ℕ) : 0 ≤ HH r C₀ t s := by unfold HH; positivity

theorem ZT_bound {T : Finset Tri} {M₀ : Finset Site} {C₀ r : ℝ} (hr : 0 < r) (hC : 0 ≤ C₀) (hT : InjC C₀ T) (ni : ∀ s ∈ M₀, ¬∀ b, nb s b ∈ T) {v : All T → ℂ}
    (sup : ∀ μ, v μ ≠ 0 → ∀ s : ↥(legs T), s.1 ∈ M₀ → μ s = none) (par : ∀ μ, v μ ≠ 0 → ∃ m : ↥(legs T ∩ M₀) → Option (Fin 2), Good T (put _ (ex μ) m))
    (M : Finset Site) : ZT r T M v ≤ HH r C₀ T.card (sites T).card * ZT r T M₀ v := by
  have cE : Fintype.card (Ends T) = (sites T).card * 2 := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
  obtain ⟨P, hP⟩ : ∃ P, P = ZT r T M₀ v := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min 1 r ^ ((sites T).card * 2) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; have := lt_min one_pos hr; positivity
  have P0 : 0 ≤ P := by
    have := ZT_low hr ni sup fun _ => none
    rw [← hP] at this
    exact le_trans (by have := lt_min one_pos hr; positivity) this
  have pt : ∀ μ₀, ‖v μ₀‖ ≤ √(C₀ * ρ⁻¹ * P) := fun μ₀ => by
    by_cases z : v μ₀ = 0
    · rw [z, norm_zero]; exact Real.sqrt_nonneg _
    obtain ⟨m, g⟩ := par μ₀ z
    obtain ⟨a, a1, a2⟩ := hT _ g
    have e : v μ₀ = ∑ ω, a ω * ∑ μ, v μ * (V T (put (legs T ∩ M₀) (ex μ) m) (ext ω) : ℂ) := by
      simp only [mul_sum]
      rw [sum_comm]
      have : ∀ μ, ∑ ω, a ω * (v μ * (V T (put (legs T ∩ M₀) (ex μ) m) (ext ω) : ℂ)) = if μ = μ₀ then v μ else 0 := fun μ => by
        have t : ∑ ω, a ω * (v μ * (V T (put (legs T ∩ M₀) (ex μ) m) (ext ω) : ℂ)) = v μ * ∑ ω, a ω * (V T (put (legs T ∩ M₀) (ex μ) m) (ext ω) : ℂ) := by
          rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
        rw [t, a1]
        by_cases n : μ = μ₀
        · rw [if_pos n, if_pos (by rw [n]; exact fun _ _ => rfl), mul_one]
        · rw [if_neg n]
          by_cases zz : v μ = 0
          · rw [zz, zero_mul]
          · rw [if_neg, mul_zero]
            refine fun q => n (funext fun s => ?_)
            have q' := q s.1 s.2
            by_cases k : s.1 ∈ M₀
            · rw [sup μ zz s k, sup μ₀ z s k]
            · have k' : s.1 ∉ legs T ∩ M₀ := fun j => k (mem_inter.1 j).2
              rw [put_out k', put_out k'] at q'
              exact (put_in s.2).symm.trans (q'.trans (put_in s.2))
      rw [sum_congr rfl fun μ _ => this μ, Finset.sum_ite_eq' univ μ₀, if_pos (mem_univ _)]
    refine Real.le_sqrt_of_sq_le ?_
    have low := ZT_low hr ni sup m
    rw [cE, ← hρ, ← hP] at low
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ ω : ↥(sites T) → Fin 2, ‖∑ μ, v μ * (V T (put (legs T ∩ M₀) (ex μ) m) (ext ω) : ℂ)‖ ^ 2 := ⟨_, rfl⟩
    have Q0 : 0 ≤ Q := by rw [hQ]; exact sum_nonneg fun _ _ => sq_nonneg _
    have n1 : ‖v μ₀‖ ≤ ∑ ω, ‖a ω‖ * ‖∑ μ, v μ * (V T (put (legs T ∩ M₀) (ex μ) m) (ext ω) : ℂ)‖ := by
      rw [e]; exact (norm_sum_le _ _).trans (sum_le_sum fun ω _ => (norm_mul _ _).le)
    have n2 : ‖v μ₀‖ ^ 2 ≤ C₀ * Q :=
      (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans (by rw [← hQ]; exact mul_le_mul_of_nonneg_right a2 Q0))
    have n3 : Q ≤ ρ⁻¹ * P := by rw [← hQ] at low; rw [inv_mul_eq_div, le_div_iff₀ ρ0]; linarith
    calc _ ≤ C₀ * Q := n2
      _ ≤ C₀ * (ρ⁻¹ * P) := mul_le_mul_of_nonneg_left n3 hC
      _ = _ := by ring
  have S : ∑ μ, ‖v μ‖ ≤ 3 ^ (sites T).card * √(C₀ * ρ⁻¹ * P) := by
    refine (sum_le_sum fun μ _ => pt μ).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have b : Fintype.card (All T) ≤ 3 ^ (sites T).card := by
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe]
      exact Nat.pow_le_pow_right (by omega) (card_le_card (filter_subset _ _))
    exact_mod_cast b
  have up := ZT_up (M := M) hr v
  have sq : √(C₀ * ρ⁻¹ * P) = √(C₀ * ρ⁻¹) * √P := Real.sqrt_mul (by positivity) _
  rw [← hP]
  refine up.trans ?_
  have c1 : (Fintype.card (Ends T → Bool) : ℝ) = 2 ^ ((sites T).card * 2) := by rw [Fintype.card_fun, cE]; simp
  have c2 : (Fintype.card (Ends T → Fin 2) : ℝ) = 2 ^ ((sites T).card * 2) := by rw [Fintype.card_fun, cE]; simp
  rw [c1, c2, cE]
  have k : (4 ^ T.card * ∑ μ, ‖v μ‖) ^ 2 ≤ (4 ^ T.card * (3 ^ (sites T).card * √(C₀ * ρ⁻¹))) ^ 2 * P := by
    have : (4 ^ T.card * (3 ^ (sites T).card * √(C₀ * ρ⁻¹))) ^ 2 * P = (4 ^ T.card * (3 ^ (sites T).card * √(C₀ * ρ⁻¹ * P))) ^ 2 := by
      rw [sq]; nth_rewrite 1 [← Real.sq_sqrt P0]; ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left S (by positivity)) 2
  unfold HH
  rw [← hρ]
  calc _ ≤ (2 : ℝ) ^ ((sites T).card * 2) * (2 ^ ((sites T).card * 2) * ((1 + r) ^ ((sites T).card * 2) * ((4 ^ T.card * (3 ^ (sites T).card * √(C₀ * ρ⁻¹))) ^ 2 * P))) := by gcongr
    _ = _ := by ring

/-- **Lemma 3.3 (iii), general**: the ratio of one more cut step `e` inside `T` -/
theorem Z_step {C T : Finset Tri} (h : Disjoint C T) {C₀ r : ℝ} (hr : 0 < r) (hC : 0 ≤ C₀) (hT : InjC C₀ T) {ι : Type*} [Fintype ι] {L : ι → Label} {M : Finset Site}
    (hL : ∀ i s, s ∈ M ∨ s ∉ legs (C ∪ T) → L i s = none) {e : Site} (he : ∀ b, nb e b ∈ T)
    (alt : (∃ s ∈ M, s ∈ legs T) ∨ (∀ s ∈ M, ∀ b, nb s b ∈ T) ∧ ∀ i, Good (C ∪ T) (L i)) (x : ι → ℂ) :
    Zg r (C ∪ T) (insert e M) L x ≤ HH r C₀ T.card (sites T).card * (1 + 2 / r) ^ (sites T).card * Zg r (C ∪ T) M L x := by
  obtain ⟨M₀, h0⟩ : ∃ M₀, M₀ = M.filter fun s => ¬∀ b, nb s b ∈ T := ⟨_, rfl⟩
  obtain ⟨N, h1⟩ : ∃ N, N = M.filter fun s => ∀ b, nb s b ∈ T := ⟨_, rfl⟩
  have MU : M = M₀ ∪ N := by rw [h0, h1, union_comm]; exact (filter_union_filter_not_eq _ _).symm
  have sub0 : ∀ s ∈ M₀, s ∈ M ∧ ¬∀ b, nb s b ∈ T := fun s hs => by rw [h0] at hs; exact mem_filter.1 hs
  have subN : ∀ s ∈ N, s ∈ M ∧ ∀ b, nb s b ∈ T := fun s hs => by rw [h1] at hs; exact mem_filter.1 hs
  obtain ⟨w, y, w0, y1, y2, lo⟩ := loc h M₀ L (fun i s q => hL i s (q.imp (fun k => (sub0 s k).1) id)) hr.le x
  have e1 : insert e M = M₀ ∪ insert e N := by rw [MU, union_insert]
  have e2 := lo (insert e N) fun s hs => by
    rcases mem_insert.1 hs with q | q
    · rw [q]; exact he
    · exact (subN s q).2
  have e3 := lo ∅ fun s hs => absurd hs (notMem_empty s)
  rw [union_empty] at e3
  have par : ∀ k μ, y k μ ≠ 0 → ∃ m : ↥(legs T ∩ M₀) → Option (Fin 2), Good T (put _ (ex μ) m) := fun k μ hy => by
    rcases alt with ⟨s, s1, s2⟩ | ⟨s1, s2⟩
    · have sK : s ∈ legs T ∩ M₀ := mem_inter.2 ⟨s2, by rw [h0]; exact mem_filter.2 ⟨s1, fun q => not_leg q s2⟩⟩
      have a : put (legs T ∩ M₀) (ex μ) (fun _ => some 0) s ≠ none := by rw [put_in sK]; exact Option.some_ne_none _
      rcases one_leg s2 _ a with g | g
      · exact ⟨_, g⟩
      · refine ⟨fun q => if q.1 = s then none else some 0, ?_⟩
        have e : put (legs T ∩ M₀) (ex μ) (fun q => if q.1 = s then none else some 0) = Function.update (put (legs T ∩ M₀) (ex μ) fun _ => some 0) s none := by
          funext q
          rcases eq_or_ne q s with rfl | n
          · rw [put_in sK, Function.update_self, if_pos rfl]
          · rw [Function.update_of_ne n]
            by_cases hs : q ∈ legs T ∩ M₀
            · rw [put_in hs, put_in hs, if_neg n]
            · rw [put_out hs, put_out hs]
        rw [e]; exact g
    · have z : M₀ = ∅ := eq_empty_of_forall_notMem fun s hs => (sub0 s hs).2 (s1 s (sub0 s hs).1)
      refine ⟨fun _ => none, (good_congr fun s _ => put_out fun q => ?_).2 (y2 z s2 k μ hy)⟩
      rw [z] at q; exact notMem_empty _ (mem_inter.1 q).2
  have up : Zg r (C ∪ T) (insert e M) L x ≤ HH r C₀ T.card (sites T).card * Zg r (C ∪ T) M₀ L x := by
    rw [e1, e2, e3, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (ZT_bound hr hC hT (fun s hs => (sub0 s hs).2) (y1 k) (par k) (M₀ ∪ insert e N)) (w0 k)
    linarith
  have Z0 : 0 ≤ Zg r (C ∪ T) M₀ L x := sum_nonneg fun q _ => sum_nonneg fun σ _ => by
    split_ifs
    · exact mul_nonneg (wgt_nonneg hr.le q) (sq_nonneg _)
    · exact le_rfl
  have inT : ∀ s, (∀ b, nb s b ∈ T) → s ∈ sites T := fun s q => mem_sites'.2 (Or.inl (q _))
  have low := Zg_splits (L := L) hr.le (R := C ∪ T) (M₀ := M₀) x N fun s hs => ⟨by rw [sites_union]; exact mem_union_right _ (inT s (subN s hs).2), by
    rw [deg_eq, if_pos (mem_union_right _ ((subN s hs).2 true)), if_pos (mem_union_right _ ((subN s hs).2 false))], fun q => (sub0 s q).2 (subN s hs).2⟩
  rw [← MU] at low
  have cN : N.card ≤ (sites T).card := card_le_card fun s hs => inT s (subN s hs).2
  have g : Zg r (C ∪ T) M₀ L x ≤ (1 + 2 / r) ^ (sites T).card * Zg r (C ∪ T) M L x := by
    have p : 0 < (r / 2) ^ N.card := by positivity
    have q : 1 ≤ (1 + 2 / r) ^ (sites T).card * (r / 2) ^ N.card := by
      have a : (1 : ℝ) ≤ (1 + 2 / r) ^ N.card * (r / 2) ^ N.card := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        have : (1 + 2 / r) * (r / 2) = r / 2 + 1 := by field_simp
        rw [this]; linarith [hr]
      refine a.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ cN) p.le)
      have : 0 < 2 / r := by positivity
      linarith
    calc _ ≤ ((1 + 2 / r) ^ (sites T).card * (r / 2) ^ N.card) * Zg r (C ∪ T) M₀ L x := le_mul_of_one_le_left Z0 q
      _ = (1 + 2 / r) ^ (sites T).card * ((r / 2) ^ N.card * Zg r (C ∪ T) M₀ L x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)
  calc _ ≤ HH r C₀ T.card (sites T).card * Zg r (C ∪ T) M₀ L x := up
    _ ≤ HH r C₀ T.card (sites T).card * ((1 + 2 / r) ^ (sites T).card * Zg r (C ∪ T) M L x) := mul_le_mul_of_nonneg_left g (HH_nonneg hr _ _ _)
    _ = _ := by ring
#print axioms Z_step
end KagomeGap.Kagome
