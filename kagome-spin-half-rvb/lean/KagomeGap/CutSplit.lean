import KagomeGap.CutForm

/-! **Lemma 3.3 (ii)**: `Z_x(M + e) ≥ (r/2) Z_x(M)`; `Z_x(∅) = ‖V_R x‖²`; so `Z_x(M) > 0` for every `x ≠ 0` of the right parity. -/

namespace KagomeGap.Kagome
open Finset
variable {R : Finset Tri}

theorem used_ends (c : Choice R) (s : Site) : used c s = usedEnd c s true + usedEnd c s false := by
  simp only [used, usedEnd, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  cases hu : p.1.1.up <;> simp

theorem usedEnd_sum (c : Choice R) (s : Site) (b : Bool) :
    usedEnd c s b = ∑ t : ↥R, ∑ k : Fin 3, if t.1.side k = s then (if t.1.up = b then uses (c t) k else 0) else 0 := by
  rw [usedEnd, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_
  by_cases h1 : t.1.side k = s <;> by_cases h2 : t.1.up = b <;> simp [uses, h1, h2]

theorem usedEnd_off (c : Choice R) {s : Site} {b : Bool} (h : nb s b ∉ R) : usedEnd c s b = 0 := by
  rw [usedEnd_sum]
  refine sum_eq_zero fun t _ => sum_eq_zero fun k _ => ?_
  by_cases h1 : t.1.side k = s
  · by_cases h2 : t.1.up = b
    · refine absurd ?_ h
      rw [← h2, ← ((side_iff _ _ _).1 h1).1]; exact t.2
    · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1]

theorem ampM_am (c : Choice R) (σ : Site → Bool → Fin 2) : ampM c σ = ∏ t : ↥R, am (c t) t.1 fun s => σ s t.1.up := rfl

theorem VM_sum (M : Finset Site) (l : Label) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) :
    VM R M l q σ = ∑ c : Choice R, if Ok R l (fun s => σ s true) ∧ CoversM M c l q then ampM c σ else 0 := by
  unfold VM
  by_cases h : Ok R l fun s => σ s true
  · rw [if_pos (show ∀ s ∈ legs R, l s = none ∨ l s = some (σ s true) from h)]
    exact sum_congr rfl fun c _ => by simp [h]
  · rw [if_neg (show ¬∀ s ∈ legs R, l s = none ∨ l s = some (σ s true) from h)]
    simp [h]

/-- the end `β` of `e` is used inside, the other one is not -/
def setQ (q : Site → Bool → Bool) (e : Site) (β : Bool) : Site → Bool → Bool := fun s b => if s = e then decide (b = β) else q s b

theorem VM_split {M : Finset Site} {e : Site} (he : e ∈ sites R) (hM : e ∉ M) (hd : deg R e = 2) (l : Label) (q : Site → Bool → Bool)
    (σ : Site → Bool → Fin 2) : VM R M l q σ = VM R (insert e M) l (setQ q e true) σ + VM R (insert e M) l (setQ q e false) σ := by
  rw [VM_sum, VM_sum, VM_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨Off, hOff⟩ : ∃ Off : Prop, Off ↔ ∀ s ∈ sites R, s ≠ e → if s ∈ M then ∀ b, usedEnd c s b = (if q s b then 1 else 0)
    else used c s = if deg R s = 1 ∧ l s ≠ none then 0 else 1 := ⟨_, Iff.rfl⟩
  have h1 : CoversM M c l q ↔ Off ∧ used c e = 1 := by
    rw [hOff]
    constructor
    · intro h
      refine ⟨fun s hs _ => h s hs, ?_⟩
      have := h e he
      rwa [if_neg hM, if_neg (by rw [hd]; simp)] at this
    · rintro ⟨h, h1⟩ s hs
      by_cases n : s = e
      · subst n; rwa [if_neg hM, if_neg (by rw [hd]; simp)]
      · exact h s hs n
  have h2 : ∀ β, CoversM (insert e M) c l (setQ q e β) ↔ Off ∧ usedEnd c e β = 1 ∧ usedEnd c e (!β) = 0 := by
    intro β
    rw [hOff]
    have o : ∀ s, s ≠ e → ((if s ∈ insert e M then ∀ b, usedEnd c s b = (if setQ q e β s b then 1 else 0)
        else used c s = if deg R s = 1 ∧ l s ≠ none then 0 else 1) ↔ (if s ∈ M then ∀ b, usedEnd c s b = (if q s b then 1 else 0)
        else used c s = if deg R s = 1 ∧ l s ≠ none then 0 else 1)) := fun s n => by
      have a : s ∈ insert e M ↔ s ∈ M := by simp [n]
      have b : ∀ b, setQ q e β s b = q s b := fun b => if_neg n
      simp only [a, b]
    constructor
    · intro h
      refine ⟨fun s hs n => (o s n).1 (h s hs), ?_⟩
      have := h e he
      rw [if_pos (mem_insert_self _ _)] at this
      have a : usedEnd c e β = 1 := by have := this β; simpa [setQ] using this
      have b : usedEnd c e (!β) = 0 := by have := this (!β); simpa [setQ] using this
      exact ⟨a, b⟩
    · rintro ⟨h, h1, h2⟩ s hs
      by_cases n : s = e
      · subst n
        rw [if_pos (mem_insert_self _ _)]
        intro b
        cases β <;> cases b <;> simp_all [setQ]
      · exact (o s n).2 (h s hs n)
  have u := used_ends c e
  by_cases hO : Ok R l fun s => σ s true
  · by_cases hF : Off
    · simp only [h1, h2, hO, hF, true_and, Bool.not_true, Bool.not_false]
      split_ifs <;> omega
    · simp [h1, h2, hF]
  · simp [hO]

theorem wgt_nonneg {r : ℝ} (hr : 0 ≤ r) {E : Type*} [Fintype E] (q : E → Bool) : 0 ≤ wgt r q :=
  prod_nonneg fun e _ => by split_ifs <;> first | exact zero_le_one | exact hr

theorem Z_nonneg {r : ℝ} (hr : 0 ≤ r) (M : Finset Site) (x : Lab R → ℂ) : 0 ≤ Z r R M x :=
  sum_nonneg fun q _ => sum_nonneg fun σ _ => by
    split_ifs
    · exact mul_nonneg (wgt_nonneg hr q) (sq_nonneg _)
    · exact le_rfl

theorem Z_zero (r : ℝ) (M : Finset Site) : Z r R M 0 = 0 := by simp [Z]

/-- **Lemma 3.3 (ii)** -/
theorem Z_split {r : ℝ} (hr : 0 ≤ r) {M : Finset Site} {e : Site} (he : e ∈ sites R) (hM : e ∉ M) (hd : deg R e = 2) (x : Lab R → ℂ) :
    r / 2 * Z r R M x ≤ Z r R (insert e M) x := by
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
  unfold Z
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun q σ => if Tied (insert e M) q σ then _ else (0 : ℝ)), mul_sum]
  refine sum_le_sum fun σ _ => ?_
  obtain ⟨T, hT⟩ : ∃ T : (↥(sites R) × Bool → Bool) → ℝ, ∀ q, T q = if Tied (insert e M) q σ then
    wgt r q * ‖∑ l, x l * (VM R (insert e M) l.ext (eL true q) (eL 0 σ) : ℂ)‖ ^ 2 else 0 := ⟨_, fun _ => rfl⟩
  have T0 : ∀ q, 0 ≤ T q := fun q => by
    rw [hT]; split_ifs
    · exact mul_nonneg (wgt_nonneg hr q) (sq_nonneg _)
    · exact le_rfl
  rw [← sum_congr rfl fun q _ => hT q]
  have s1 : ∀ q, r / 2 * (if Tied M q σ then wgt r q * ‖∑ l, x l * (VM R M l.ext (eL true q) (eL 0 σ) : ℂ)‖ ^ 2 else 0) ≤
      if Tied M q σ then T (up true q) + T (up false q) else 0 := fun q => by
    by_cases h : Tied M q σ
    · rw [if_pos h, if_pos h, hT, hT, if_pos (u2 _ _ _ h), if_pos (u2 _ _ _ h), u3 _ _ _ h, u3 _ _ _ h, u1, u1]
      have e1 : ∑ l, x l * (VM R M l.ext (eL true q) (eL 0 σ) : ℂ) =
          ∑ l, x l * (VM R (insert e M) l.ext (setQ (eL true q) e true) (eL 0 σ) : ℂ) +
          ∑ l, x l * (VM R (insert e M) l.ext (setQ (eL true q) e false) (eL 0 σ) : ℂ) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [VM_split he hM hd]; push_cast; ring
      rw [e1]
      set a := ∑ l, x l * (VM R (insert e M) l.ext (setQ (eL true q) e true) (eL 0 σ) : ℂ)
      set b := ∑ l, x l * (VM R (insert e M) l.ext (setQ (eL true q) e false) (eL 0 σ) : ℂ)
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

/-- **nothing cut: the norm of `V_R x`** -/
theorem Z_empty (r : ℝ) (x : Lab R → ℂ) : Z r R ∅ x = ∑ σ : ↥(sites R) → Fin 2, ‖∑ l, x l * (V R l.ext (ext σ) : ℂ)‖ ^ 2 := by
  unfold Z
  rw [Finset.sum_eq_single fun _ => true]
  · symm
    refine Finset.sum_of_injOn (fun σ p => σ p.1) (fun σ _ σ' _ h => funext fun s => congrFun h (s, true)) (fun _ _ => mem_coe.2 (mem_univ _))
      (fun σ _ h => if_neg fun t => h ⟨fun s => σ (s, true), mem_coe.2 (mem_univ _), funext fun p => ?_⟩) fun σ _ => ?_
    · obtain ⟨s, b⟩ := p
      cases b
      · exact (t s (notMem_empty _)).2
      · rfl
    · rw [if_pos (show Tied (R := R) ∅ (fun _ => true) (fun p => σ p.1) from fun s _ => ⟨fun _ => rfl, rfl⟩)]
      have w : wgt r (fun _ : ↥(sites R) × Bool => true) = 1 := by simp [wgt]
      rw [w, one_mul]
      congr 2
  · intro q _ hq
    refine sum_eq_zero fun σ _ => if_neg fun t => hq (funext fun p => (t p.1 (notMem_empty _)).1 p.2)
  · exact fun q => absurd (mem_univ _) q

theorem Lab.agree {l l' : Lab R} (h : Agree R l.ext l'.ext) : l = l' :=
  Subtype.ext (funext fun s => by have := h s.1 s.2; rwa [Lab.ext, Lab.ext, put_in s.2, put_in s.2] at this)

theorem Z_pos_empty {r : ℝ} (hR : Inj R) {x : Lab R → ℂ} (hx : x ≠ 0) : 0 < Z r R ∅ x := by
  rw [Z_empty]
  refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h => hx (funext fun l => ?_)
  have z := (sum_eq_zero_iff_of_nonneg fun σ _ => sq_nonneg _).1 h.symm
  refine hR.sum univ Lab.ext (fun l _ => l.2) (fun l _ l' _ a => Lab.agree a) x (fun σ => ?_) l (mem_univ _)
  have := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (z (fun s => σ s.1) (mem_univ _)))
  rw [← this]
  refine sum_congr rfl fun l _ => ?_
  rw [V_on l.ext fun s hs => (ext_at (fun s : ↥(sites R) => σ s.1) ⟨s, hs⟩).symm]

/-- `Z_x(M) > 0` -/
theorem Z_pos {r : ℝ} (hr : 0 < r) (hR : Inj R) {x : Lab R → ℂ} (hx : x ≠ 0) {M : Finset Site} (hM : ∀ s ∈ M, s ∈ sites R ∧ deg R s = 2) :
    0 < Z r R M x := by
  induction M using Finset.induction_on with
  | empty => exact Z_pos_empty hR hx
  | insert e M he ih =>
    obtain ⟨h1, h2⟩ := hM e (mem_insert_self _ _)
    have := ih fun s hs => hM s (mem_insert_of_mem hs)
    exact (by positivity : 0 < r / 2 * Z r R M x).trans_le (Z_split hr.le h1 he h2 x)
#print axioms Z_split
#print axioms Z_pos
end KagomeGap.Kagome
