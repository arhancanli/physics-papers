import KagomeGap.Glue

/-! **`V` is injective: the induction step.** `Inj R`: on the labels of the right parity `V_R` has a left inverse.
`inj_glue`: if `A` and `B` are disjoint, share a site and are injective, then `A ∪ B` is. The left inverse `dual` is explicit;
`dual_zero`, `dual_congr` say what it does to `V_B |b>` times a function of the other spins (used for the kernel). -/

namespace KagomeGap.Kagome
open Finset

abbrev Fn := (Site → Fin 2) → ℂ
/-- `V_R |l>` as a complex function of the configuration -/
def Vc (R : Finset Tri) (l : Label) : Fn := fun σ => (V R l σ : ℂ)
/-- the same label on the legs -/
def Agree (R : Finset Tri) (l l' : Label) : Prop := ∀ s ∈ legs R, l s = l' s
instance (R : Finset Tri) (l l' : Label) : Decidable (Agree R l l') := by unfold Agree; infer_instance
instance (R : Finset Tri) (l : Label) : Decidable (Good R l) := by unfold Good; infer_instance

/-- **the statement**: a left inverse of `V_R` on the labels of the right parity -/
def Inj (R : Finset Tri) : Prop := ∀ l₀, Good R l₀ → ∃ φ : Fn →ₗ[ℂ] ℂ, ∀ l, φ (Vc R l) = if Agree R l l₀ then 1 else 0

/-- in words: no linear relation between the vectors of different labels -/
theorem Inj.sum {R : Finset Tri} (h : Inj R) {ι : Type*} (s : Finset ι) (L : ι → Label) (hg : ∀ i ∈ s, Good R (L i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, Agree R (L j) (L i) → j = i) (x : ι → ℂ) (h0 : ∀ σ, ∑ i ∈ s, x i * (V R (L i) σ : ℂ) = 0) :
    ∀ i ∈ s, x i = 0 := by
  intro i hi
  obtain ⟨φ, hφ⟩ := h (L i) (hg i hi)
  have e : ∑ j ∈ s, x j • Vc R (L j) = 0 := by
    funext σ; rw [Finset.sum_apply]; exact h0 σ
  have := congrArg φ e
  rw [map_sum, map_zero, Finset.sum_eq_single i, map_smul, hφ, if_pos (show Agree R (L i) (L i) from fun _ _ => rfl), smul_eq_mul, mul_one] at this
  · exact this
  · intro j hj ne
    rw [map_smul, hφ, if_neg fun a => ne (hd i hi j hj a), smul_zero]
  · exact fun q => absurd hi q

theorem good_congr {R : Finset Tri} {l l' : Label} (h : ∀ s ∈ legs R, l s = l' s) : Good R l ↔ Good R l' := by
  have e : ((sites R).filter fun s => ¬(deg R s = 1 ∧ l s ≠ none)) = (sites R).filter fun s => ¬(deg R s = 1 ∧ l' s ≠ none) :=
    filter_congr fun s hs => by
      by_cases d : deg R s = 1
      · rw [h s (mem_filter.2 ⟨hs, d⟩)]
      · simp [d]
  rw [Good, Good, cnt, cnt, e]

def mrg (F : Finset Tri) (ρ σ : Site → Fin 2) : Site → Fin 2 := fun s => if s ∈ sites F then ρ s else σ s
/-- `β` does not depend on the spins of `F` -/
def Free (F : Finset Tri) (β : Fn) : Prop := ∀ σ σ', (∀ s, s ∉ sites F → σ s = σ' s) → β σ = β σ'

section Two
variable {A B : Finset Tri}

theorem cnt_glue (h : Disjoint A B) (l : Label) (m : ↥(sh A B) → Option (Fin 2)) :
    cnt A (put _ l (flp m)) + cnt B (put _ l m) = cnt (A ∪ B) l := by
  have a1 : ∀ s (hs : s ∈ sh A B), (¬(deg A s = 1 ∧ put _ l (flp m) s ≠ none)) ↔ m ⟨s, hs⟩ ≠ none := fun s hs => by
    rw [put_in hs, (deg_sh h hs).1]; by_cases z : m ⟨s, hs⟩ = none <;> simp [flp, z]
  have a2 : ∀ s (hs : s ∈ sh A B), (¬(deg B s = 1 ∧ put _ l m s ≠ none)) ↔ m ⟨s, hs⟩ = none := fun s hs => by
    rw [put_in hs, (deg_sh h hs).2]; by_cases z : m ⟨s, hs⟩ = none <;> simp [z]
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext s
    rw [mem_union, mem_filter, mem_filter, mem_filter, sites_union, mem_union, deg_union h]
    by_cases hR : s ∈ sites A <;> by_cases hT : s ∈ sites B
    · have hs : s ∈ sh A B := mem_inter.2 ⟨hR, hT⟩
      rw [a1 s hs, a2 s hs, (deg_sh h hs).1, (deg_sh h hs).2]
      by_cases z : m ⟨s, hs⟩ = none <;> simp [z, hR, hT]
    · have n : s ∉ sh A B := fun q => hT (mem_inter.1 q).2
      simp [put_out n, deg_off hT, hR, hT]
    · have n : s ∉ sh A B := fun q => hR (mem_inter.1 q).1
      simp [put_out n, deg_off hR, hR, hT]
    · simp [hR, hT]
  · rw [disjoint_left]
    intro s x y
    obtain ⟨x1, x2⟩ := mem_filter.1 x
    obtain ⟨y1, y2⟩ := mem_filter.1 y
    have hs : s ∈ sh A B := mem_inter.2 ⟨x1, y1⟩
    exact (a1 s hs).1 x2 ((a2 s hs).1 y2)

/-- used by `B` and outside-value `σ` where `q = false` resp. `true` -/
def pat (S : Finset Site) (q : Site → Bool) (σ : Site → Fin 2) : ↥S → Option (Fin 2) := fun s => if q s.1 then some (σ s.1) else none
def z0 : Site → Fin 2 := fun _ => 0

theorem flp_pat (S : Finset Site) (q : Site → Bool) (σ σ' : Site → Fin 2) : flp (pat S q σ) = flp (pat S q σ') := by
  funext s; by_cases z : q s.1 = true <;> simp [flp, pat, z]

/-- which shared sites `A` uses: none, or only `s₀`, so that `A` gets the right parity -/
def qq (A : Finset Tri) (S : Finset Site) (s₀ : Site) (l : Label) : Site → Bool :=
  if Good A (put S l (flp (pat S (fun _ => false) z0))) then fun _ => false else fun s => decide (s = s₀)
def lA (A : Finset Tri) (S : Finset Site) (s₀ : Site) (l : Label) : Label := put S l (flp (pat S (qq A S s₀ l) z0))
def lB (A : Finset Tri) (S : Finset Site) (s₀ : Site) (l : Label) (σ : Site → Fin 2) : Label := put S l (pat S (qq A S s₀ l) σ)

theorem good_lA (h : Disjoint A B) {s₀ : Site} (h0 : s₀ ∈ sh A B) (l : Label) : Good A (lA A (sh A B) s₀ l) := by
  unfold lA qq
  split_ifs with g
  · exact g
  · have hn : s₀ ∉ (sites A).filter fun s => ¬(deg A s = 1 ∧ put (sh A B) l (flp (pat _ (fun _ => false) z0)) s ≠ none) := fun q => by
      have := (mem_filter.1 q).2
      rw [put_in h0, (deg_sh h h0).1] at this
      simp [flp, pat] at this
    have e : ((sites A).filter fun s => ¬(deg A s = 1 ∧ put (sh A B) l (flp (pat _ (fun s => decide (s = s₀)) z0)) s ≠ none)) =
        insert s₀ ((sites A).filter fun s => ¬(deg A s = 1 ∧ put (sh A B) l (flp (pat _ (fun _ => false) z0)) s ≠ none)) := by
      ext s
      rw [mem_insert, mem_filter, mem_filter]
      by_cases hs : s ∈ sh A B
      · have d := (deg_sh h hs).1
        have hA := (mem_inter.1 hs).1
        rcases eq_or_ne s s₀ with rfl | e
        · simp [put_in hs, flp, pat, d, hA]
        · simp [put_in hs, flp, pat, d, hA, e]
      · have e : s ≠ s₀ := fun q => hs (q ▸ h0)
        simp [put_out hs, e]
    have c : cnt A (put (sh A B) l (flp (pat _ (fun s => decide (s = s₀)) z0))) =
        cnt A (put (sh A B) l (flp (pat _ (fun _ => false) z0))) + 1 := by
      unfold cnt; rw [e, card_insert_eq_ite, if_neg hn]
    rw [Good, c]
    exact Nat.even_add_one.2 g

theorem good_lB (h : Disjoint A B) {s₀ : Site} (h0 : s₀ ∈ sh A B) {l : Label} (g : Good (A ∪ B) l) (σ : Site → Fin 2) :
    Good B (lB A (sh A B) s₀ l σ) := by
  have c := cnt_glue h l (pat _ (qq A (sh A B) s₀ l) σ)
  rw [flp_pat _ _ σ z0] at c
  have a := good_lA h h0 l
  unfold Good at *
  change cnt A (lA A (sh A B) s₀ l) + cnt B (lB A (sh A B) s₀ l σ) = _ at c
  rw [← c] at g
  exact (Nat.even_add.1 g).1 a

open Classical in
/-- a left inverse, chosen once for every label -/
noncomputable def ch (R : Finset Tri) (l : Label) : Fn →ₗ[ℂ] ℂ :=
  if h : ∃ φ : Fn →ₗ[ℂ] ℂ, ∀ l', φ (Vc R l') = if Agree R l' l then 1 else 0 then h.choose else 0

theorem ch_spec {R : Finset Tri} (hR : Inj R) {l : Label} (g : Good R l) (l' : Label) :
    ch R l (Vc R l') = if Agree R l' l then 1 else 0 := by
  have h := hR l g
  unfold ch; rw [dif_pos h]; exact h.choose_spec l'

def cut (R : Finset Tri) (l : Label) : Label := fun s => if s ∈ legs R then l s else none
noncomputable def chA (R : Finset Tri) (l : Label) : Fn →ₗ[ℂ] ℂ := ch R (cut R l)

theorem chA_spec {R : Finset Tri} (hR : Inj R) {l : Label} (g : Good R l) (l' : Label) :
    chA R l (Vc R l') = if Agree R l' l then 1 else 0 := by
  have e : ∀ s ∈ legs R, cut R l s = l s := fun s hs => if_pos hs
  rw [chA, ch_spec hR ((good_congr e).2 g)]
  exact if_congr (forall₂_congr fun s hs => by rw [e s hs]) rfl rfl

theorem chA_congr {R : Finset Tri} {l l' : Label} (h : ∀ s ∈ legs R, l s = l' s) : chA R l = chA R l' := by
  have : cut R l = cut R l' := by
    funext s; unfold cut; split_ifs with hs
    · exact h s hs
    · rfl
  rw [chA, this, chA]

/-- the left inverse of `B`, with the label that fits the spins at the shared sites -/
noncomputable def Psi (A B : Finset Tri) (s₀ : Site) (l₀ : Label) : Fn →ₗ[ℂ] Fn where
  toFun F := fun σ => if ∀ s ∈ sh A B, qq A (sh A B) s₀ l₀ s = false → σ s = 0 then
    ch B (lB A (sh A B) s₀ l₀ σ) (fun ρ => F (mrg B ρ σ)) else 0
  map_add' F G := by
    funext σ
    rw [Pi.add_apply]
    split_ifs
    · exact map_add (ch B _) (fun ρ => F (mrg B ρ σ)) fun ρ => G (mrg B ρ σ)
    · rw [add_zero]
  map_smul' c F := by
    funext σ
    rw [Pi.smul_apply]
    split_ifs
    · exact map_smul (ch B _) c fun ρ => F (mrg B ρ σ)
    · rw [smul_zero]

theorem Psi_B (h : Disjoint A B) (hB : Inj B) {s₀ : Site} (h0 : s₀ ∈ sh A B) {l₀ : Label} (g : Good (A ∪ B) l₀) (b : Label) {β : Fn}
    (hβ : Free B β) (σ : Site → Fin 2) : Psi A B s₀ l₀ (fun σ => Vc B b σ * β σ) σ =
      if (∀ s ∈ sh A B, qq A (sh A B) s₀ l₀ s = false → σ s = 0) ∧ Agree B b (lB A (sh A B) s₀ l₀ σ) then β σ else 0 := by
  change (if ∀ s ∈ sh A B, qq A (sh A B) s₀ l₀ s = false → σ s = 0 then
    ch B (lB A (sh A B) s₀ l₀ σ) (fun ρ => Vc B b (mrg B ρ σ) * β (mrg B ρ σ)) else 0) = _
  have e : (fun ρ => Vc B b (mrg B ρ σ) * β (mrg B ρ σ)) = β σ • Vc B b := by
    funext ρ
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, hβ (mrg B ρ σ) σ fun s hs => if_neg hs]
    congr 1
    exact congrArg (Int.cast : ℤ → ℂ) (V_on b fun s hs => if_pos hs)
  rw [e, map_smul, ch_spec hB (good_lB h h0 g σ), smul_eq_mul]
  by_cases c : ∀ s ∈ sh A B, qq A (sh A B) s₀ l₀ s = false → σ s = 0
  · by_cases a : Agree B b (lB A (sh A B) s₀ l₀ σ)
    · rw [if_pos c, if_pos a, if_pos ⟨c, a⟩, mul_one]
    · rw [if_pos c, if_neg a, if_neg fun q => a q.2, mul_zero]
  · rw [if_neg c, if_neg fun q => c q.1]

/-- the factor of `A` in the gluing formula -/
def gam (A B : Finset Tri) (l : Label) (m : ↥(sh A B) → Option (Fin 2)) : Fn := fun σ => (V A (put _ l (flp m)) (putS _ σ m) : ℂ)

theorem gam_free (l : Label) (m : ↥(sh A B) → Option (Fin 2)) : Free B (gam A B l m) := fun σ σ' h =>
  congrArg (Int.cast : ℤ → ℂ) (V_on _ fun s hs => by
    by_cases n : s ∈ sh A B
    · rw [putS_in n, putS_in n]
    · rw [putS_out n, putS_out n]; exact h s fun q => n (mem_inter.2 ⟨hs, q⟩))

theorem Vc_glue (h : Disjoint A B) (l : Label) :
    Vc (A ∪ B) l = ∑ m : ↥(sh A B) → Option (Fin 2), fun σ => Vc B (put _ l m) σ * gam A B l m σ := by
  funext σ
  rw [Finset.sum_apply]
  simp only [Vc, gam]
  rw [glue_V h]; push_cast; rfl

theorem agree_iff (h : Disjoint A B) (l l₀ : Label) (s₀ : Site) (m : ↥(sh A B) → Option (Fin 2)) (σ : Site → Fin 2) :
    Agree B (put _ l m) (lB A (sh A B) s₀ l₀ σ) ↔
      (∀ s ∈ legs B, s ∉ sh A B → l s = l₀ s) ∧ m = pat _ (qq A (sh A B) s₀ l₀) σ := by
  constructor
  · intro H
    refine ⟨fun s hs n => ?_, funext fun ⟨s, hs⟩ => ?_⟩
    · have := H s hs; rwa [lB, put_out n, put_out n] at this
    · have := H s (mem_filter.2 ⟨(mem_inter.1 hs).2, (deg_sh h hs).2⟩); rwa [lB, put_in hs, put_in hs] at this
  · rintro ⟨H, rfl⟩ s hs
    by_cases n : s ∈ sh A B
    · rw [lB, put_in n, put_in n]
    · rw [lB, put_out n, put_out n]; exact H s hs n

theorem Psi_glue (h : Disjoint A B) (hB : Inj B) {s₀ : Site} (h0 : s₀ ∈ sh A B) {l₀ : Label} (g : Good (A ∪ B) l₀) (l : Label) :
    Psi A B s₀ l₀ (Vc (A ∪ B) l) = if ∀ s ∈ legs B, s ∉ sh A B → l s = l₀ s then
      Vc A (put (sh A B) l (flp (pat (sh A B) (qq A (sh A B) s₀ l₀) z0))) else 0 := by
  funext σ
  rw [Vc_glue h, map_sum, Finset.sum_apply, sum_congr rfl fun m _ => Psi_B h hB h0 g _ (gam_free l m) σ]
  by_cases hE : ∀ s ∈ legs B, s ∉ sh A B → l s = l₀ s
  · rw [if_pos hE, Finset.sum_eq_single (pat _ (qq A (sh A B) s₀ l₀) σ)]
    · by_cases hc : ∀ s ∈ sh A B, qq A (sh A B) s₀ l₀ s = false → σ s = 0
      · rw [if_pos ⟨hc, (agree_iff h _ _ _ _ _).2 ⟨hE, rfl⟩⟩]
        have e : putS _ σ (pat (sh A B) (qq A (sh A B) s₀ l₀) σ) = σ := by
          funext s
          by_cases n : s ∈ sh A B
          · rw [putS_in n]
            by_cases z : qq A (sh A B) s₀ l₀ s = true
            · simp [pat, z]
            · simp only [pat, if_neg z]; exact (hc s n (by simpa using z)).symm
          · rw [putS_out n]
        rw [gam, flp_pat _ _ σ z0, e, Vc]
      · rw [if_neg fun x => hc x.1]
        push_neg at hc
        obtain ⟨s, n, z, w⟩ := hc
        symm
        refine (congrArg (Int.cast : ℤ → ℂ) (V_ok fun ok => w ?_)).trans Int.cast_zero
        have := ok s (mem_filter.2 ⟨(mem_inter.1 n).1, (deg_sh h n).1⟩)
        rw [put_in n] at this
        simpa [flp, pat, z, eq_comm] using this
    · exact fun m _ hm => if_neg fun x => hm ((agree_iff h _ _ _ _ _).1 x.2).2
    · exact fun q => absurd (mem_univ _) q
  · rw [if_neg hE]
    exact sum_eq_zero fun m _ => if_neg fun x => hE ((agree_iff h _ _ _ _ _).1 x.2).1

theorem legs_union (h : Disjoint A B) (s : Site) : s ∈ legs (A ∪ B) ↔ s ∉ sh A B ∧ (s ∈ legs A ∨ s ∈ legs B) := by
  simp only [legs, mem_filter, sites_union, mem_union, deg_union h]
  by_cases hA : s ∈ sites A <;> by_cases hB : s ∈ sites B
  · have hs : s ∈ sh A B := mem_inter.2 ⟨hA, hB⟩
    simp [hs, (deg_sh h hs).1, (deg_sh h hs).2]
  · simp [sh, hA, hB, deg_off hB]
  · simp [sh, hA, hB, deg_off hA]
  · simp [hA, hB]

/-- the left inverse of `V_(A ∪ B)` -/
noncomputable def dual (A B : Finset Tri) (s₀ : Site) (l₀ : Label) : Fn →ₗ[ℂ] ℂ := (chA A (lA A (sh A B) s₀ l₀)).comp (Psi A B s₀ l₀)

theorem dual_one (h : Disjoint A B) (hA : Inj A) (hB : Inj B) {s₀ : Site} (h0 : s₀ ∈ sh A B) {l₀ : Label} (g : Good (A ∪ B) l₀)
    (l : Label) : dual A B s₀ l₀ (Vc (A ∪ B) l) = if Agree (A ∪ B) l l₀ then 1 else 0 := by
  rw [dual, LinearMap.comp_apply, Psi_glue h hB h0 g]
  by_cases hE : ∀ s ∈ legs B, s ∉ sh A B → l s = l₀ s
  · rw [if_pos hE, chA_spec hA (good_lA h h0 l₀)]
    refine if_congr ⟨fun H s hs => ?_, fun H s hs => ?_⟩ rfl rfl
    · obtain ⟨n, a | a⟩ := (legs_union h s).1 hs
      · have := H s a; rwa [lA, put_out n, put_out n] at this
      · exact hE s a n
    · by_cases n : s ∈ sh A B
      · rw [lA, put_in n, put_in n]
      · rw [lA, put_out n, put_out n]; exact H s ((legs_union h s).2 ⟨n, Or.inl hs⟩)
  · rw [if_neg hE, map_zero, if_neg fun H => hE fun s hs n => H s ((legs_union h s).2 ⟨n, Or.inr hs⟩)]

/-- **The induction step.** -/
theorem inj_glue (h : Disjoint A B) (hA : Inj A) (hB : Inj B) {s₀ : Site} (h0 : s₀ ∈ sh A B) : Inj (A ∪ B) :=
  fun l₀ g => ⟨dual A B s₀ l₀, dual_one h hA hB h0 g⟩

theorem dual_zero (h : Disjoint A B) (hB : Inj B) {s₀ : Site} (h0 : s₀ ∈ sh A B) {l₀ : Label} (g : Good (A ∪ B) l₀) (b : Label)
    {β : Fn} (hβ : Free B β) (hn : ¬∀ s ∈ legs B, s ∉ sh A B → b s = l₀ s) : dual A B s₀ l₀ (fun σ => Vc B b σ * β σ) = 0 := by
  have : Psi A B s₀ l₀ (fun σ => Vc B b σ * β σ) = 0 := by
    funext σ
    rw [Psi_B h hB h0 g b hβ]
    exact if_neg fun x => hn fun s hs n => by have := x.2 s hs; rwa [lB, put_out n] at this
  rw [dual, LinearMap.comp_apply, this, map_zero]

theorem dual_congr (h : Disjoint A B) (hB : Inj B) {s₀ : Site} (h0 : s₀ ∈ sh A B) {l₀ l₁ : Label} (g : Good (A ∪ B) l₀)
    (g' : Good (A ∪ B) l₁) {b b' : Label} {β : Fn} (hβ : Free B β) (hl : ∀ s ∈ legs A, s ∉ sh A B → l₀ s = l₁ s)
    (hb : ∀ s ∈ legs B, s ∉ sh A B → b s = l₀ s) (hb' : ∀ s ∈ legs B, s ∉ sh A B → b' s = l₁ s) (hs : ∀ s ∈ sh A B, b s = b' s) :
    dual A B s₀ l₀ (fun σ => Vc B b σ * β σ) = dual A B s₀ l₁ (fun σ => Vc B b' σ * β σ) := by
  have q : qq A (sh A B) s₀ l₀ = qq A (sh A B) s₀ l₁ := by
    have : Good A (put (sh A B) l₀ (flp (pat _ (fun _ => false) z0))) ↔ Good A (put (sh A B) l₁ (flp (pat _ (fun _ => false) z0))) :=
      good_congr fun s hs => by
        by_cases n : s ∈ sh A B
        · rw [put_in n, put_in n]
        · rw [put_out n, put_out n]; exact hl s hs n
    unfold qq; exact if_congr this rfl rfl
  have e : Psi A B s₀ l₀ (fun σ => Vc B b σ * β σ) = Psi A B s₀ l₁ (fun σ => Vc B b' σ * β σ) := by
    funext σ
    rw [Psi_B h hB h0 g b hβ, Psi_B h hB h0 g' b' hβ, q]
    refine if_congr (and_congr Iff.rfl (forall₂_congr fun s hs' => ?_)) rfl rfl
    by_cases n : s ∈ sh A B
    · rw [lB, lB, put_in n, put_in n, hs s n, q]
    · rw [lB, lB, put_out n, put_out n]; exact ⟨fun _ => hb' s hs' n, fun _ => hb s hs' n⟩
  have f : chA A (lA A (sh A B) s₀ l₀) = chA A (lA A (sh A B) s₀ l₁) := chA_congr fun s hs' => by
    by_cases n : s ∈ sh A B
    · rw [lA, lA, put_in n, put_in n, q]
    · rw [lA, lA, put_out n, put_out n]; exact hl s hs' n
  rw [dual, dual, LinearMap.comp_apply, LinearMap.comp_apply, e, f]
end Two
#print axioms inj_glue
#print axioms dual_congr
end KagomeGap.Kagome
