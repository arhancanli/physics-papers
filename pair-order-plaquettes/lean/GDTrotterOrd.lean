import GDTrotterExp
import GDTrotterSum
import GDBlocks

/-!
# Continuous time, part 3: time-ordered products with four letters

`TO`: the time-ordered product of four odd letters at the times `t 0, ..., t 3` in `exp (-β H)`, later times to the left,
with the sign of the sorting permutation.  `four_letters`: the sums over slices converge to the integral of `TO`.
-/

open Filter Topology MeasureTheory Finset

noncomputable section

namespace GD

/-! ## Definitions -/

section Defs
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- `e^{-(β-s₀)H} O₀ e^{-(s₀-s₁)H} O₁ e^{-(s₁-s₂)H} O₂ e^{-(s₂-s₃)H} O₃ e^{-s₃H}`. -/
def tprod4 (H : 𝔸) (β : ℝ) (s : Fin 4 → ℝ) (O : Fin 4 → 𝔸) : 𝔸 :=
  NormedSpace.exp (-(β - s 0) • H) * O 0 * (NormedSpace.exp (-(s 0 - s 1) • H) * O 1)
    * (NormedSpace.exp (-(s 1 - s 2) • H) * O 2) * (NormedSpace.exp (-(s 2 - s 3) • H) * O 3) * NormedSpace.exp (-(s 3) • H)

open Classical in
/-- `T[O₀(t₀) O₁(t₁) O₂(t₂) O₃(t₃)]` inside `tr e^{-βH}`: the permutation that puts later times to the left, with its sign. -/
def TO (tr : 𝔸 → ℝ) (H : 𝔸) (β : ℝ) (t : Fin 4 → ℝ) (O : Fin 4 → 𝔸) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), if StrictAnti (t ∘ σ) then
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * tr (tprod4 H β (t ∘ σ) (O ∘ σ)) else 0

theorem TO_eq (tr : 𝔸 → ℝ) (H : 𝔸) (β : ℝ) {t : Fin 4 → ℝ} (O : Fin 4 → 𝔸) {σ : Equiv.Perm (Fin 4)}
    (hσ : StrictAnti (t ∘ σ)) :
    TO tr H β t O = ((Equiv.Perm.sign σ : ℤ) : ℝ) * tr (tprod4 H β (t ∘ σ) (O ∘ σ)) := by
  unfold TO
  rw [sum_eq_single σ]
  · rw [if_pos hσ]
  · intro σ' _ hne
    rw [if_neg]
    intro h'
    apply hne
    have h1 : StrictMono (fun j => - t (σ' j)) := fun a b h => neg_lt_neg (h' h)
    have h2 : StrictMono (fun j => - t (σ j)) := fun a b h => neg_lt_neg (hσ h)
    have h3 := (StrictMono.range_inj_of_wellFoundedLT h1 h2).1 (by
      ext x
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨σ.symm (σ' j), by simp⟩
      · rintro ⟨j, rfl⟩; exact ⟨σ'.symm (σ j), by simp⟩)
    have hinj : Function.Injective t := by
      intro a b hab
      have := hσ.injective (a₁ := σ.symm a) (a₂ := σ.symm b) (by simpa using hab)
      exact σ.symm.injective this
    ext a : 1
    exact hinj (neg_injective (congrFun h3 a))
  · simp

/-- Permuting the letters gives the sign of the permutation. -/
theorem TO_perm (tr : 𝔸 → ℝ) (H : 𝔸) (β : ℝ) (t : Fin 4 → ℝ) (O : Fin 4 → 𝔸) (τ : Equiv.Perm (Fin 4)) :
    TO tr H β (t ∘ τ) (O ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℝ) * TO tr H β t O := by
  unfold TO
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  show (if StrictAnti (t ∘ (τ * σ : Equiv.Perm (Fin 4))) then ((Equiv.Perm.sign σ : ℤ) : ℝ)
      * tr (tprod4 H β (t ∘ (τ * σ : Equiv.Perm (Fin 4))) (O ∘ (τ * σ : Equiv.Perm (Fin 4)))) else 0)
    = ((Equiv.Perm.sign τ : ℤ) : ℝ) * (if StrictAnti (t ∘ (τ * σ : Equiv.Perm (Fin 4))) then
      ((Equiv.Perm.sign (τ * σ) : ℤ) : ℝ) * tr (tprod4 H β (t ∘ (τ * σ : Equiv.Perm (Fin 4)))
        (O ∘ (τ * σ : Equiv.Perm (Fin 4)))) else 0)
  split_ifs with h
  · have h2 : (((Equiv.Perm.sign τ : ℤ) : ℝ)) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    generalize tr (tprod4 H β (t ∘ (τ * σ : Equiv.Perm (Fin 4))) (O ∘ (τ * σ : Equiv.Perm (Fin 4)))) = Y
    rw [Equiv.Perm.sign_mul]
    push_cast
    linear_combination (-(((Equiv.Perm.sign σ : ℤ) : ℝ) * Y)) * h2
  · simp

end Defs

/-! ## The sign -/

theorem sign_table : ∀ σ : Equiv.Perm (Fin 4), σ 0 < σ 1 → σ 2 < σ 3 →
    (if σ 0 ≤ σ 2 then (-1 : ℤ) else 1) * (if σ 0 ≤ σ 3 then (-1 : ℤ) else 1)
      * ((if σ 1 ≤ σ 2 then (-1 : ℤ) else 1) * (if σ 1 ≤ σ 3 then (-1 : ℤ) else 1)) = (Equiv.Perm.sign σ : ℤ) := by
  decide

/-- The sign `es` of Theorem 4.1 is the sign of the sorting permutation. -/
theorem es_sign {K : Type} [Fintype K] [LinearOrder K] {κ : Fin 4 → K} {σ : Equiv.Perm (Fin 4)} (hσ : StrictMono (κ ∘ σ))
    (h1 : κ 0 < κ 1) (h2 : κ 2 < κ 3) :
    es (Electrons.pairParity (κ 0) (κ 1)) (κ 2) (κ 3) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  have hle : ∀ a b, κ a ≤ κ b ↔ σ⁻¹ a ≤ σ⁻¹ b := fun a b => by
    have := hσ.le_iff_le (a := σ⁻¹ a) (b := σ⁻¹ b)
    simpa using this
  have hlt : ∀ a b, κ a < κ b ↔ σ⁻¹ a < σ⁻¹ b := fun a b => by
    have := hσ.lt_iff_lt (a := σ⁻¹ a) (b := σ⁻¹ b)
    simpa using this
  have h := sign_table σ⁻¹ ((hlt 0 1).1 h1) ((hlt 2 3).1 h2)
  rw [Equiv.Perm.sign_inv] at h
  rw [es_pair h1 h2, ← h]
  simp only [le1, hle]
  push_cast
  rfl

theorem abs_es_le {K : Type} [Fintype K] [LinearOrder K] (a b u v : K) : |es (Electrons.pairParity a b) u v| ≤ 1 := by
  unfold es
  rw [abs_prod]
  exact (prod_eq_one fun x _ => by unfold Electrons.pairParity; split_ifs <;> simp).le

/-! ## The discrete path -/

section Path
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable {I : Type} [Fintype I] [LinearOrder I]

/-- The four letters at the steps `κ j`. -/
def ins {K : Type} [DecidableEq K] (κ : Fin 4 → K) (O : Fin 4 → 𝔸) (x : K) : 𝔸 :=
  (if x = κ 0 then O 0 else if x = κ 1 then O 1 else 1) * (if x = κ 2 then O 2 else if x = κ 3 then O 3 else 1)

/-- One slice, with insertions `J`. -/
def slice (f : I → ℝ → 𝔸) (δ : ℝ) (J : I → 𝔸) : 𝔸 := ((letters I).map fun i => J i * f i δ).prod

/-- `N + 1` slices of length `δ`, with insertions `J`. -/
def dpath (f : I → ℝ → 𝔸) (N : ℕ) (δ : ℝ) (J : Fin (N + 1) ×ₗ I → 𝔸) : 𝔸 :=
  ((letters (Fin (N + 1) ×ₗ I)).map fun x => J x * f (ofLex x).2 δ).prod

/-- The summand of Theorem 4.1 for the letters at `κ 0 < κ 1`, `κ 2 < κ 3`. -/
def disc (tr : 𝔸 → ℝ) (f : I → ℝ → 𝔸) (N : ℕ) (δ : ℝ) (κ : Fin 4 → Fin (N + 1) ×ₗ I) (O : Fin 4 → 𝔸) : ℝ :=
  if κ 0 < κ 1 ∧ κ 2 < κ 3 then es (Electrons.pairParity (κ 0) (κ 1)) (κ 2) (κ 3) * tr (dpath f N δ (ins κ O)) else 0

theorem letters_fin (n : ℕ) : letters (Fin n) = List.finRange n :=
  letters_unique _ (List.pairwise_lt_finRange n) List.mem_finRange

theorem dpath_seg (f : I → ℝ → 𝔸) (N : ℕ) (δ : ℝ) (J : Fin (N + 1) ×ₗ I → 𝔸) (P : 𝔸) :
    dpath f N δ J = seg (fun m => if h : m < N + 1 then slice f δ (fun i => J (toLex (⟨m, h⟩, i))) else P) 0 (N + 1) := by
  have hf : ∀ (l : List (Fin (N + 1))) (g : Fin (N + 1) ×ₗ I → 𝔸),
      ((l.flatMap fun k => (letters I).map fun y => toLex (k, y)).map g).prod
        = (l.map fun k => ((letters I).map fun y => g (toLex (k, y))).prod).prod := by
    intro l g
    induction l with
    | nil => simp
    | cons k l ih => simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons,
        List.map_map, Function.comp_def]
  unfold dpath seg
  rw [letters_lex, hf, letters_fin, Nat.sub_zero, ← List.range_eq_range', ← List.map_coe_finRange_eq_range, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp, k.2, dite_true]
  rfl

omit [NormedAlgebra ℝ 𝔸] [Fintype I] in
theorem prod_ite_eq_list (l : List I) (hl : l.Nodup) (i₀ : I) (x : 𝔸) :
    (l.map fun i => if i = i₀ then x else 1).prod = if i₀ ∈ l then x else 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2]
    by_cases h : i = i₀
    · subst h; simp [hl.1]
    · simp [h, Ne.symm h]

theorem slice_tendsto {f : I → ℝ → 𝔸} {X : I → 𝔸} (hf : ∀ i, Curve (f i) (X i)) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (i₀ : I) (x : 𝔸) : Tendsto (fun N => slice f (δ N) fun i => if i = i₀ then x else 1) atTop (𝓝 x) := by
  have h := tendsto_list_prod (f := fun i N => (if i = i₀ then x else 1) * f i (δ N)) (x := atTop)
    (a := fun i => (if i = i₀ then x else 1) * 1) (letters I) fun i _ => ((hf i).tendsto.comp hδ).const_mul _
  simp only [mul_one] at h
  rw [prod_ite_eq_list _ letters_nodup, if_pos (mem_letters i₀)] at h
  exact h

omit [NormedAlgebra ℝ 𝔸] [Fintype I] in
theorem ins_at {N : ℕ} {p : Fin 4 → Fin (N + 1)} (hp : Function.Injective p) (i : Fin 4 → I) (O : Fin 4 → 𝔸) (j : Fin 4)
    (i' : I) : ins (fun j => toLex (p j, i j)) O (toLex (p j, i')) = if i' = i j then O j else 1 := by
  have e : ∀ j', (toLex (p j, i') = toLex (p j', i j')) ↔ (j = j' ∧ i' = i j') := fun j' => by
    rw [toLex_inj, Prod.mk.injEq, hp.eq_iff]
  unfold ins
  simp only [e]
  fin_cases j <;> simp

omit [NormedAlgebra ℝ 𝔸] [Fintype I] in
theorem ins_off {N : ℕ} {p : Fin 4 → Fin (N + 1)} (i : Fin 4 → I) (O : Fin 4 → 𝔸) {m : Fin (N + 1)} (hm : ∀ j, m ≠ p j)
    (i' : I) : ins (fun j => toLex (p j, i j)) O (toLex (m, i')) = 1 := by
  have e : ∀ j', ¬ (toLex (m, i') = toLex (p j', i j')) := fun j' h => by
    rw [toLex_inj, Prod.mk.injEq] at h; exact hm j' h.1
  unfold ins
  simp only [e, if_false, mul_one]

/-- The path with the four letters in different slices. -/
theorem dpath_four (f : I → ℝ → 𝔸) (N : ℕ) (δ : ℝ) {p : Fin 4 → Fin (N + 1)} (i : Fin 4 → I) (O : Fin 4 → 𝔸)
    {σ : Equiv.Perm (Fin 4)} (hσ : StrictMono (p ∘ σ)) :
    dpath f N δ (ins (fun j => toLex (p j, i j)) O)
      = slice f δ (fun _ => 1) ^ (p (σ 0) : ℕ) * slice f δ (fun i' => if i' = i (σ 0) then O (σ 0) else 1)
        * (slice f δ (fun _ => 1) ^ ((p (σ 1) : ℕ) - ((p (σ 0) : ℕ) + 1)) * slice f δ (fun i' => if i' = i (σ 1) then O (σ 1) else 1))
        * (slice f δ (fun _ => 1) ^ ((p (σ 2) : ℕ) - ((p (σ 1) : ℕ) + 1)) * slice f δ (fun i' => if i' = i (σ 2) then O (σ 2) else 1))
        * (slice f δ (fun _ => 1) ^ ((p (σ 3) : ℕ) - ((p (σ 2) : ℕ) + 1)) * slice f δ (fun i' => if i' = i (σ 3) then O (σ 3) else 1))
        * slice f δ (fun _ => 1) ^ (N + 1 - ((p (σ 3) : ℕ) + 1)) := by
  have hp : Function.Injective p := by
    intro a b hab
    have := hσ.injective (a₁ := σ.symm a) (a₂ := σ.symm b) (by simpa using hab)
    exact σ.symm.injective this
  rw [dpath_seg f N δ _ (slice f δ fun _ => 1),
    seg_four _ (slice f δ fun _ => 1) (q := fun j => (p (σ j) : ℕ)) (fun a b h => hσ h) (p (σ 3)).2 ?_]
  · have h : ∀ j : Fin 4, (if h : (p (σ j) : ℕ) < N + 1 then
        slice f δ (fun i' => ins (fun j => toLex (p j, i j)) O (toLex (⟨p (σ j), h⟩, i'))) else slice f δ fun _ => 1)
        = slice f δ (fun i' => if i' = i (σ j) then O (σ j) else 1) := fun j => by
      rw [dif_pos (p (σ j)).2]
      exact congrArg _ (funext fun i' => ins_at hp i O (σ j) i')
    simp only [h]
  · intro m hm
    split_ifs with h
    · refine congrArg _ (funext fun i' => ins_off i O (fun j hj => ?_) i')
      have := hm (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      exact this (congrArg Fin.val hj)
    · rfl

end Path

end GD
