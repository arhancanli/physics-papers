import KagomeGap.First1
import KagomeGap.CutDep

/-! **One cut step changes the form by a bounded factor** (Lemma 3.3 (iii) for `M = ∅`), with a constant that is the same at every place:
if both triangles at `e` lie in a tile `T ⊆ B`, then `Z_x({e}) ≤ h Z_x(∅)`. The left inverse of `V_T` (`Inj`) gives the labels of `T` back. -/

namespace KagomeGap.Kagome
open Finset

theorem VM_congr {R : Finset Tri} {M : Finset Site} {l l' : Label} (h : Agree R l l') (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) :
    VM R M l q σ = VM R M l' q σ := by
  rw [VM_sum, VM_sum]
  refine sum_congr rfl fun c _ => if_congr (and_congr (forall₂_congr fun s hs => by rw [h s hs]) (forall₂_congr fun s hs => ?_)) rfl rfl
  by_cases d : deg R s = 1
  · rw [h s (mem_filter.2 ⟨hs, d⟩)]
  · simp [d]

theorem VM_le (R : Finset Tri) (M : Finset Site) (l : Label) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) :
    ‖(VM R M l q σ : ℂ)‖ ≤ 4 ^ R.card := by
  have a : ∀ (o : Option (Fin 3)) (t : Tri) (σ : Site → Fin 2), |am o t σ| ≤ 1 := fun o t σ => by
    cases o with
    | none => simp [am]
    | some f => simp only [am, sing]; split_ifs <;> simp
  have b : |VM R M l q σ| ≤ ∑ _c : Choice R, 1 := by
    rw [VM_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    split_ifs
    · rw [ampM_am]
      exact prod_induction _ (fun z : ℤ => |z| ≤ 1) (fun u v hu hv => by rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v]) (by simp) fun t _ => a _ _ _
    · simp
  have c : ∑ _c : Choice R, (1 : ℤ) = 4 ^ R.card := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe]; simp
  rw [c] at b
  rw [Complex.norm_intCast]; exact_mod_cast b

/-- `Inj` with a number -/
def InjC (C₀ : ℝ) (R : Finset Tri) : Prop := ∀ l₀, Good R l₀ → ∃ a : (↥(sites R) → Fin 2) → ℂ,
  (∀ l, ∑ ω, a ω * (V R l (ext ω) : ℂ) = if Agree R l l₀ then 1 else 0) ∧ ∑ ω, ‖a ω‖ ^ 2 ≤ C₀

theorem injC_of_inj {R : Finset Tri} (h : Inj R) : ∃ C₀, 0 ≤ C₀ ∧ InjC C₀ R := by
  choose φ hφ using fun L : Lab R => h L.ext L.2
  obtain ⟨δ, hδ⟩ : ∃ δ : (↥(sites R) → Fin 2) → Fn, ∀ ω σ, δ ω σ = if (fun s => σ s.1) = ω then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have e : ∀ l, Vc R l = ∑ ω, (V R l (ext ω) : ℂ) • δ ω := fun l => by
    funext σ
    rw [Finset.sum_apply, Finset.sum_eq_single fun s => σ s.1]
    · rw [Pi.smul_apply, hδ, if_pos rfl, smul_eq_mul, mul_one, Vc]
      exact congrArg (Int.cast : ℤ → ℂ) (V_on l fun s hs => (ext_at (fun s : ↥(sites R) => σ s.1) ⟨s, hs⟩).symm)
    · intro ω _ hω
      rw [Pi.smul_apply, hδ, if_neg (Ne.symm hω), smul_zero]
    · exact fun q => absurd (mem_univ _) q
  refine ⟨∑ L : Lab R, ∑ ω, ‖φ L (δ ω)‖ ^ 2, sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _, fun l₀ g => ?_⟩
  have g' : Even (cnt R (put (legs R) (fun _ => none) fun s => l₀ s.1)) := (good_congr fun s hs => by rw [put_in hs]).2 g
  refine ⟨fun ω => φ ⟨_, g'⟩ (δ ω), fun l => ?_, ?_⟩
  · have := hφ ⟨_, g'⟩ l
    rw [e l, map_sum] at this
    simp only [map_smul, smul_eq_mul] at this
    rw [sum_congr rfl fun ω _ => mul_comm _ _, this]
    refine if_congr (forall₂_congr fun s hs => ?_) rfl rfl
    rw [ext_leg' hs]
  · exact single_le_sum (f := fun L : Lab R => ∑ ω, ‖φ L (δ ω)‖ ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ _)
where
  ext_leg' {R : Finset Tri} {l₀ : Label} {g : Even (cnt R (put (legs R) (fun _ => none) fun s => l₀ s.1))} {s : Site} (hs : s ∈ legs R) :
      Lab.ext (⟨fun s => l₀ s.1, g⟩ : Lab R) s = l₀ s := put_in hs

noncomputable def siE (z : ℤ × ℤ) (F : Finset Tri) : ↥(sites F) ≃ ↥(sites (shift z F)) :=
  Equiv.ofBijective (fun s => ⟨mvS z s.1, site_shift.2 s.2⟩) ⟨fun _ _ h => Subtype.ext (mvS_inj z (congrArg Subtype.val h)),
    fun s => by obtain ⟨r, hr, e⟩ := site_of_shift s.2; exact ⟨⟨r, hr⟩, Subtype.ext e⟩⟩

theorem injC_shift (z : ℤ × ℤ) {F : Finset Tri} {C₀ : ℝ} (h : InjC C₀ F) : InjC C₀ (shift z F) := by
  intro l₀ g
  obtain ⟨a, a1, a2⟩ := h _ ((good_shift z F l₀).1 g)
  have k : ∀ f : ↥(sites F) → Fin 2, (fun s => ((siE z F).arrowCongr (Equiv.refl (Fin 2))) f (siE z F s)) = f := fun f => by
    funext s; simp [Equiv.arrowCongr]
  refine ⟨fun ω => a fun s => ω (siE z F s), fun l => ?_, ?_⟩
  · rw [← ((siE z F).arrowCongr (Equiv.refl (Fin 2))).sum_comp]
    have e : ∀ f : ↥(sites F) → Fin 2, (a fun s => ((siE z F).arrowCongr (Equiv.refl (Fin 2))) f (siE z F s)) *
        (V (shift z F) l (ext (((siE z F).arrowCongr (Equiv.refl (Fin 2))) f)) : ℂ) = a f * (V F (l ∘ mvS z) (ext f) : ℂ) := fun f => by
      rw [k f, V_shift]
      congr 2
      refine V_on _ fun s hs => ?_
      rw [Function.comp_apply, ext, dif_pos (site_shift.2 hs), ext, dif_pos hs]
      exact congrFun (k f) ⟨s, hs⟩
    rw [sum_congr rfl fun f _ => e f, a1]
    refine if_congr ⟨fun H s hs => ?_, fun H s hs => H _ (mem_legs_shift.2 hs)⟩ rfl rfl
    obtain ⟨r, -, rfl⟩ := site_of_shift (mem_filter.1 hs).1
    exact H r (mem_legs_shift.1 hs)
  · rw [← ((siE z F).arrowCongr (Equiv.refl (Fin 2))).sum_comp]
    exact (le_of_eq (sum_congr rfl fun f _ => congrArg (fun g => ‖a g‖ ^ 2) (k f))).trans a2

section Point
variable {C T : Finset Tri}

/-- **at every configuration outside `T`** -/
theorem pt (h : Disjoint C T) {e : Site} (he : e ∈ sites T) (heC : e ∉ sites C) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hT : InjC C₀ T)
    (x : Lab (C ∪ T) → ℂ) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) (tied : ∀ s ∈ sites (C ∪ T), s ≠ e → σ s true = σ s false) :
    ‖∑ l, x l * (VM (C ∪ T) {e} l.ext q σ : ℂ)‖ ^ 2 ≤ (Fintype.card (Lab T) * 4 ^ T.card : ℝ) ^ 2 * (C₀ *
      ∑ ω : ↥(sites T) → Fin 2, ‖∑ l, x l * (V (C ∪ T) l.ext (mrg T (ext ω) fun s => σ s true) : ℂ)‖ ^ 2) := by
  obtain ⟨y, hy⟩ : ∃ y : Lab T → (Site → Fin 2) → ℂ, ∀ μ ρ, y μ ρ = ∑ l, ∑ m : ↥(sh C T) → Option (Fin 2),
    if Agree T (put _ l.ext m) μ.ext then x l * (V C (put _ l.ext (flp m)) (putS _ ρ m) : ℂ) else 0 := ⟨_, fun _ _ => rfl⟩
  have ex : ∀ W : Label → ℂ, (∀ l l', Agree T l l' → W l = W l') → ∀ ρ, ∑ l, x l * ∑ m : ↥(sh C T) → Option (Fin 2),
      W (put _ l.ext m) * (V C (put _ l.ext (flp m)) (putS _ ρ m) : ℂ) = ∑ μ, y μ ρ * W μ.ext := by
    intro W hW ρ
    simp only [hy, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    by_cases z : V C (put _ l.ext (flp m)) (putS _ ρ m) = 0
    · rw [z]; simp
    · have g : Good T (put _ l.ext m) := by
        have a := not_imp_comm.1 (fun h => V_bad h _) z
        have b := cnt_glue h l.ext m
        have c := l.2
        change Even (cnt (C ∪ T) l.ext) at c
        rw [← b] at c
        exact (Nat.even_add.1 c).1 a
      have g' : Even (cnt T (put (legs T) (fun _ => none) fun s => put (sh C T) l.ext m s.1)) := (good_congr fun s hs => by rw [put_in hs]).2 g
      have ag : Agree T (put _ l.ext m) (Lab.ext (⟨_, g'⟩ : Lab T)) := fun s hs =>
        show put _ l.ext m s = put (legs T) (fun _ => none) (fun s : ↥(legs T) => put (sh C T) l.ext m s.1) s from by rw [put_in hs]
      rw [Finset.sum_eq_single (⟨_, g'⟩ : Lab T), if_pos ag, ← hW _ _ ag]
      · ring
      · intro μ _ hμ
        rw [if_neg fun a => hμ (Lab.agree fun s hs => (a s hs).symm.trans (ag s hs)), zero_mul]
      · exact fun q => absurd (mem_univ _) q
  have A : ∑ l, x l * (VM (C ∪ T) {e} l.ext q σ : ℂ) = ∑ μ, y μ (fun s => σ s true) * (VM T {e} μ.ext q σ : ℂ) := by
    rw [← ex (fun n => (VM T {e} n q σ : ℂ)) (fun l l' a => by rw [VM_congr a])]
    refine sum_congr rfl fun l _ => ?_
    rw [VM_glue h (fun s hs => by rw [mem_singleton.1 hs]; exact ⟨he, heC⟩) _ _ _ fun s hs n => tied s hs fun q => n (mem_singleton.2 q)]
    push_cast; rfl
  have B : ∀ ω : ↥(sites T) → Fin 2, ∑ l, x l * (V (C ∪ T) l.ext (mrg T (ext ω) fun s => σ s true) : ℂ) =
      ∑ μ, y μ (fun s => σ s true) * (V T μ.ext (ext ω) : ℂ) := fun ω => by
    have e1 : ∀ μ, y μ (mrg T (ext ω) fun s => σ s true) = y μ fun s => σ s true := fun μ => by
      rw [hy, hy]
      refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
      rw [V_on (σ' := putS (sh C T) (fun s => σ s true) m) _ fun s hs => ?_]
      by_cases n : s ∈ sh C T
      · rw [putS_in n, putS_in n]
      · rw [putS_out n, putS_out n]; exact if_neg fun q => n (mem_inter.2 ⟨hs, q⟩)
    have e2 : ∀ μ : Lab T, V T μ.ext (mrg T (ext ω) fun s => σ s true) = V T μ.ext (ext ω) := fun μ => V_on _ fun s hs => if_pos hs
    have e3 : ∑ μ, y μ (fun s => σ s true) * (V T μ.ext (ext ω) : ℂ) = ∑ μ, y μ (mrg T (ext ω) fun s => σ s true) *
        (V T μ.ext (mrg T (ext ω) fun s => σ s true) : ℂ) := sum_congr rfl fun μ _ => by rw [e1 μ, e2 μ]
    rw [e3, ← ex (fun n => (V T n (mrg T (ext ω) fun s => σ s true) : ℂ)) fun l l' a => by rw [V_congr a]]
    refine sum_congr rfl fun l _ => ?_
    rw [glue_V h]; push_cast; rfl
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ ω : ↥(sites T) → Fin 2, ‖∑ l, x l * (V (C ∪ T) l.ext (mrg T (ext ω) fun s => σ s true) : ℂ)‖ ^ 2 := ⟨_, rfl⟩
  rw [← hG]
  have G0 : 0 ≤ G := by rw [hG]; exact sum_nonneg fun _ _ => sq_nonneg _
  have D : ∀ μ, ‖y μ fun s => σ s true‖ ≤ √(C₀ * G) := fun μ => by
    obtain ⟨a, a1, a2⟩ := hT μ.ext μ.2
    have e : (y μ fun s => σ s true) = ∑ ω, a ω * ∑ l, x l * (V (C ∪ T) l.ext (mrg T (ext ω) fun s => σ s true) : ℂ) := by
      simp only [B, mul_sum]
      rw [sum_comm]
      have : ∀ ν : Lab T, ∑ ω, a ω * ((y ν fun s => σ s true) * (V T ν.ext (ext ω) : ℂ)) = if ν = μ then (y ν fun s => σ s true) else 0 := fun ν => by
        have t : ∑ ω, a ω * ((y ν fun s => σ s true) * (V T ν.ext (ext ω) : ℂ)) = (y ν fun s => σ s true) * ∑ ω, a ω * (V T ν.ext (ext ω) : ℂ) := by
          rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
        rw [t, a1]
        by_cases n : ν = μ
        · rw [if_pos n, if_pos (by rw [n]; exact fun _ _ => rfl), mul_one]
        · rw [if_neg n, if_neg fun q => n (Lab.agree q), mul_zero]
      rw [sum_congr rfl fun ν _ => this ν, Finset.sum_ite_eq' univ μ, if_pos (mem_univ _)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [e]
    have n1 : ‖∑ ω, a ω * ∑ l, x l * (V (C ∪ T) l.ext (mrg T (ext ω) fun s => σ s true) : ℂ)‖ ≤
        ∑ ω, ‖a ω‖ * ‖∑ l, x l * (V (C ∪ T) l.ext (mrg T (ext ω) fun s => σ s true) : ℂ)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun ω _ => (norm_mul _ _).le)
    refine (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    rw [← hG]; exact mul_le_mul_of_nonneg_right a2 G0
  have E : ‖∑ l, x l * (VM (C ∪ T) {e} l.ext q σ : ℂ)‖ ≤ (Fintype.card (Lab T) * 4 ^ T.card : ℝ) * √(C₀ * G) := by
    rw [A]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun μ _ => (norm_mul _ _).le.trans
      (mul_le_mul (D μ) (VM_le T {e} μ.ext q σ) (norm_nonneg _) (Real.sqrt_nonneg _))).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]; exact le_of_eq (by ring)
  refine (pow_le_pow_left₀ (norm_nonneg _) E 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₀ G0)]
end Point

theorem prod_mono01 {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact mul_le_mul (h i) ih (prod_nonneg fun _ _ => h0 _) ((h0 i).trans (h i))

/-- the ends of one step carry at most `(1 + r)²` -/
theorem wgt_one {R : Finset Tri} {r : ℝ} (hr : 0 ≤ r) {e : Site} (he : e ∈ sites R) {q : ↥(sites R) × Bool → Bool} {σ : ↥(sites R) × Bool → Fin 2}
    (t : Tied {e} q σ) : wgt r q ≤ (1 + r) ^ 2 := by
  have a : ∏ p : ↥(sites R) × Bool, (if p.1 = ⟨e, he⟩ then 1 + r else (1 : ℝ)) = (1 + r) ^ 2 := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, prod_mul_distrib]
    rw [Finset.prod_ite_eq' univ _ fun _ => 1 + r, if_pos (mem_univ _)]; ring
  rw [← a]
  refine prod_mono01 _ _ _ (fun p => by split_ifs <;> first | exact zero_le_one | exact hr) fun p => ?_
  by_cases n : p.1 = ⟨e, he⟩
  · rw [if_pos n]; split_ifs <;> linarith
  · rw [if_neg n, (t p.1 fun h => n (Subtype.ext (mem_singleton.1 h))).1 p.2]; simp

/-- a sum over the configurations with one cut step -/
theorem sum_tied {R : Finset Tri} {e : Site} (he : e ∈ sites R) {f : (↥(sites R) → Fin 2) → ℝ} (f0 : ∀ σ, 0 ≤ f σ) :
    ∑ q : ↥(sites R) × Bool → Bool, ∑ σ : ↥(sites R) × Bool → Fin 2, (if Tied {e} q σ then f fun s => σ (s, true) else 0) ≤ 8 * ∑ σ, f σ := by
  rw [← Fintype.sum_prod_type', ← sum_filter]
  let g : (↥(sites R) × Bool → Bool) × (↥(sites R) × Bool → Fin 2) → (Bool → Bool) × Fin 2 × (↥(sites R) → Fin 2) :=
    fun p => (fun b => p.1 (⟨e, he⟩, b), p.2 (⟨e, he⟩, false), fun s => p.2 (s, true))
  have inj : Set.InjOn g (univ.filter fun p : (↥(sites R) × Bool → Bool) × (↥(sites R) × Bool → Fin 2) => Tied {e} p.1 p.2 : Finset _) := by
    rintro ⟨q, σ⟩ h ⟨q', σ'⟩ h' E
    have t := (mem_filter.1 h).2
    have t' := (mem_filter.1 h').2
    have E1 := congrFun (Prod.mk.inj E).1
    have E2 := (Prod.mk.inj (Prod.mk.inj E).2).1
    have E3 := congrFun (Prod.mk.inj (Prod.mk.inj E).2).2
    have off : ∀ s : ↥(sites R), s ≠ ⟨e, he⟩ → s.1 ∉ ({e} : Finset Site) := fun s n h => n (Subtype.ext (mem_singleton.1 h))
    refine Prod.ext (funext fun ⟨s, b⟩ => ?_) (funext fun ⟨s, b⟩ => ?_)
    · by_cases n : s = ⟨e, he⟩
      · subst n; exact E1 b
      · exact ((t s (off s n)).1 b).trans ((t' s (off s n)).1 b).symm
    · cases b
      · by_cases n : s = ⟨e, he⟩
        · subst n; exact E2
        · exact ((t s (off s n)).2.symm.trans (E3 s)).trans (t' s (off s n)).2
      · exact E3 s
  calc _ = ∑ p ∈ univ.filter (fun p : (↥(sites R) × Bool → Bool) × (↥(sites R) × Bool → Fin 2) => Tied {e} p.1 p.2), f (g p).2.2 := rfl
    _ = ∑ p ∈ (univ.filter fun p : (↥(sites R) × Bool → Bool) × (↥(sites R) × Bool → Fin 2) => Tied {e} p.1 p.2).image g, f p.2.2 :=
        (sum_image (f := fun p => f p.2.2) inj).symm
    _ ≤ ∑ p : (Bool → Bool) × Fin 2 × (↥(sites R) → Fin 2), f p.2.2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => f0 _
    _ = 8 * ∑ σ, f σ := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast; ring

/-- writing a configuration of `T` into one of `R ⊇ T` -/
theorem sum_mrg {R T : Finset Tri} (hT : T ⊆ R) (f : (Site → Fin 2) → ℝ) :
    ∑ σ : ↥(sites R) → Fin 2, ∑ ω : ↥(sites T) → Fin 2, f (mrg T (ext ω) (ext σ)) = 2 ^ (sites T).card * ∑ σ : ↥(sites R) → Fin 2, f (ext σ) := by
  let g : (↥(sites R) → Fin 2) × (↥(sites T) → Fin 2) → (↥(sites R) → Fin 2) × (↥(sites T) → Fin 2) :=
    fun p => (fun s => if h : s.1 ∈ sites T then p.2 ⟨s.1, h⟩ else p.1 s, fun s => p.1 ⟨s.1, sites_mono hT s.2⟩)
  have inv : Function.Involutive g := fun p => by
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
    · by_cases h : s.1 ∈ sites T <;> simp [g, h]
    · simp [g]
  have e : ∀ p : (↥(sites R) → Fin 2) × (↥(sites T) → Fin 2), f (mrg T (ext p.2) (ext p.1)) = f (ext (g p).1) := fun p => by
    congr 1
    funext s
    by_cases h : s ∈ sites T
    · have h' := sites_mono hT h
      simp [mrg, ext, g, h, h']
    · by_cases h' : s ∈ sites R <;> simp [mrg, ext, g, h, h']
  have e4 : ∑ p, f (ext (g p).1) = ∑ p : (↥(sites R) → Fin 2) × (↥(sites T) → Fin 2), f (ext p.1) := Equiv.sum_comp inv.toPerm fun p => f (ext p.1)
  rw [← Fintype.sum_prod_type' (f := fun (σ : ↥(sites R) → Fin 2) (ω : ↥(sites T) → Fin 2) => f (mrg T (ext ω) (ext σ))),
    sum_congr rfl fun p _ => e p, e4, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [← mul_sum]; push_cast; rfl

/-- **Lemma 3.3 (iii), `M = ∅`** -/
theorem Z_one {C T B : Finset Tri} (hB : C ∪ T = B) (h : Disjoint C T) {e : Site} (he : e ∈ sites T) (heC : e ∉ sites C) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hT : InjC C₀ T) {r : ℝ} (hr : 0 ≤ r) (x : Lab B → ℂ) :
    Z r B {e} x ≤ (1 + r) ^ 2 * (((Fintype.card (Lab T) * 4 ^ T.card : ℝ) ^ 2 * C₀) * (8 * 2 ^ (sites T).card)) * Z r B ∅ x := by
  subst hB
  have heB : e ∈ sites (C ∪ T) := by rw [sites_union]; exact mem_union_right _ he
  obtain ⟨g, hg⟩ : ∃ g : (Site → Fin 2) → ℝ, ∀ ρ, g ρ = ‖∑ l, x l * (V (C ∪ T) l.ext ρ : ℂ)‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Fintype.card (Lab T) * 4 ^ T.card : ℝ) ^ 2 * C₀ := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have g0 : ∀ ρ, 0 ≤ g ρ := fun ρ => by rw [hg]; exact sq_nonneg _
  obtain ⟨F, hF⟩ : ∃ F : (↥(sites (C ∪ T)) → Fin 2) → ℝ, ∀ τ, F τ = (1 + r) ^ 2 * (c * ∑ ω : ↥(sites T) → Fin 2, g (mrg T (ext ω) (ext τ))) :=
    ⟨_, fun _ => rfl⟩
  have F0 : ∀ τ, 0 ≤ F τ := fun τ => by rw [hF]; exact mul_nonneg (by positivity) (mul_nonneg c0 (sum_nonneg fun _ _ => g0 _))
  have s1 : Z r (C ∪ T) {e} x ≤ ∑ q : ↥(sites (C ∪ T)) × Bool → Bool, ∑ σ : ↥(sites (C ∪ T)) × Bool → Fin 2,
      (if Tied {e} q σ then F fun s => σ (s, true) else 0) := by
    unfold Z
    refine sum_le_sum fun q _ => sum_le_sum fun σ _ => ?_
    by_cases t : Tied {e} q σ
    · rw [if_pos t, if_pos t, hF]
      refine mul_le_mul (wgt_one hr heB t) ?_ (sq_nonneg _) (by positivity)
      have := pt h he heC hC₀ hT x (eL true q) (eL 0 σ) fun s hs n => by
        rw [eL, eL, dif_pos hs, dif_pos hs]; exact (t ⟨s, hs⟩ fun q => n (mem_singleton.1 q)).2
      have tr : (fun s => eL (0 : Fin 2) σ s true) = ext fun s => σ (s, true) := rfl
      rw [tr] at this
      refine this.trans (le_of_eq ?_)
      rw [hc, mul_assoc]
      refine congrArg _ (congrArg _ (sum_congr rfl fun ω _ => ?_))
      rw [hg]
    · rw [if_neg t, if_neg t]
  refine s1.trans ((sum_tied (f := F) heB F0).trans (le_of_eq ?_))
  have s2 : ∑ σ, F σ = (1 + r) ^ 2 * (c * (2 ^ (sites T).card * ∑ σ : ↥(sites (C ∪ T)) → Fin 2, g (ext σ))) := by
    rw [sum_congr rfl fun τ _ => hF τ, ← mul_sum, ← mul_sum, sum_mrg subset_union_right]
  have s3 : Z r (C ∪ T) ∅ x = ∑ σ : ↥(sites (C ∪ T)) → Fin 2, g (ext σ) := by
    rw [Z_empty]; exact sum_congr rfl fun σ _ => (hg _).symm
  rw [s2, s3, ← hc]; ring
#print axioms Z_one
end KagomeGap.Kagome
