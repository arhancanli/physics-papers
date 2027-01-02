import Heat.Thermal
import Heat.Spin
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The signs on the bonds, and the two groups

The configurations of a good vertex are `2 M` occupation numbers of site orbitals and six of edge orbitals (`E0`; the idle orbital follows from the parity).
On the four states of an edge `T_l + T_l⁺` acts with `u2`, which turns the edge electron around; `qs a` is the projection onto the eigenvalue `a ∈ {0, 1, -1}`, with
the traces `2, 1, 1`. `trace_signs`, `trace_signs_pair`: the traces of `Thermal` as sums over the signs, each a square of a trace of ONE group of spins.
-/

open Finset Matrix
open scoped symmDiff Kronecker

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Heat
open Slot

/-! ### Products of matrices at one place -/
section Places
variable {V s : Type} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s]

theorem site_add (v : V) (A B : Matrix s s ℂ) : site v (A + B) = site v A + site v B := by
  ext a b; rw [Matrix.add_apply]; unfold site; split_ifs
  · rfl
  · rw [add_zero]
theorem site_zero (v : V) : site v (0 : Matrix s s ℂ) = 0 := by ext a b; unfold site; simp
theorem site_sumA {E : Type} (v : V) (S : Finset E) (F : E → Matrix s s ℂ) : site v (∑ e ∈ S, F e) = ∑ e ∈ S, site v (F e) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact site_zero v
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, site_add, ih]
theorem site_smul (v : V) (r : ℂ) (A : Matrix s s ℂ) : site v (r • A) = r • site v A := by
  ext a b; rw [Matrix.smul_apply]; unfold site; split_ifs
  · rfl
  · rw [smul_zero]
theorem site_one (v : V) : site v (1 : Matrix s s ℂ) = 1 := by rw [site_ten, ← ten_one]; congr 1; funext y; split_ifs <;> rfl
theorem site_mulA (v : V) (A B : Matrix s s ℂ) : site v A * site v B = site v (A * B) := by
  rw [site_ten, site_ten, site_ten, ten_mul]; congr 1; funext y; rw [Pi.mul_apply]; split_ifs
  · rfl
  · rw [Matrix.one_mul]
theorem site_conj (v : V) (A : Matrix s s ℂ) : (site v A).conjTranspose = site v A.conjTranspose := by
  ext a b; rw [conjTranspose_apply]; unfold site
  by_cases h : ∀ y, y ≠ v → a y = b y
  · rw [if_pos h, if_pos fun y hy => (h y hy).symm]; rfl
  · rw [if_neg h, if_neg fun h' => h fun y hy => (h' y hy).symm, star_zero]

/-- A matrix of zeros and ones at one place. -/
theorem site_ind (v : V) (p : s → s → Prop) [∀ a b, Decidable (p a b)] (η ζ : V → s) :
    site v (fun a b => if p a b then (1 : ℂ) else 0) η ζ = if (∀ y, y ≠ v → η y = ζ y) ∧ p (η v) (ζ v) then 1 else 0 := by
  unfold site; split_ifs <;> simp_all

theorem ind_mul (P Q : Prop) [Decidable P] [Decidable Q] : (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  split_ifs <;> simp_all

/-- Two kinds of variables at every place. -/
theorem site_kron {P D : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D] (v : V) (n : Matrix P P ℂ) (m : Matrix D D ℂ) (e : s ≃ P × D) :
    site v ((n ⊗ₖ m).submatrix e e) = (site v n ⊗ₖ site v m).submatrix (fun a : V → s => (fun y => (e (a y)).1, fun y => (e (a y)).2)) (fun a => (fun y => (e (a y)).1, fun y => (e (a y)).2)) := by
  ext a b
  rw [submatrix_apply, kroneckerMap_apply]; unfold site; simp only [submatrix_apply, kroneckerMap_apply]
  by_cases h : ∀ y, y ≠ v → a y = b y
  · rw [if_pos h, if_pos fun y hy => by rw [h y hy], if_pos fun y hy => by rw [h y hy]]
  · rw [if_neg h]
    by_cases h1 : ∀ y, y ≠ v → (e (a y)).1 = (e (b y)).1
    · have h2 : ¬ ∀ y, y ≠ v → (e (a y)).2 = (e (b y)).2 := fun h2 => h fun y hy => e.injective (Prod.ext (h1 y hy) (h2 y hy))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

end Places

/-! ### The configurations of one vertex -/
section Vertex1
variable {M : ℕ}

/-- The configurations of one group at a vertex. -/
abbrev Sp (M : ℕ) := Fin M → Bool

theorem cf_ext {a b : Finset (Slot M)} (ha : a ∈ evens M) (hb : b ∈ evens M) (h : ∀ s, s ≠ idle → (s ∈ a ↔ s ∈ b)) : a = b := by
  have e1 : a.erase idle = b.erase idle := by ext s; simp only [mem_erase]; exact and_congr_right fun hs => h s hs
  have ea := (mem_filter.1 ha).2
  have eb := (mem_filter.1 hb).2
  by_cases h1 : idle ∈ a <;> by_cases h2 : idle ∈ b
  · rw [← insert_erase h1, e1, insert_erase h2]
  · exfalso; have h3 := card_erase_add_one h1; rw [e1, erase_eq_of_notMem h2] at h3
    rw [← h3] at ea; exact (Nat.even_add_one.1 ea) eb
  · exfalso; have h3 := card_erase_add_one h2; rw [← e1, erase_eq_of_notMem h1] at h3
    rw [← h3] at eb; exact (Nat.even_add_one.1 eb) ea
  · rw [← erase_eq_of_notMem h1, e1, erase_eq_of_notMem h2]

/-- The occupation numbers of a configuration. -/
def e0f (a : Cf M) : (Bool → Sp M) × (Dir 3 → Bool) := (fun f i => decide (orb f i ∈ a.1), fun c => if c.2 = true then decide (fwd c.1 ∈ a.1) else decide (bwd c.1 ∈ a.1))

theorem e0f_bij : Function.Bijective (e0f (M := M)) := by
  constructor
  · intro a b h
    refine Subtype.ext (cf_ext a.2 b.2 fun s hs => ?_)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    cases s with
    | orb f i => exact decide_eq_decide.1 (congrFun (congrFun h1 f) i)
    | fwd j => have := congrFun h2 (j, true); simpa [e0f] using this
    | bwd j => have := congrFun h2 (j, false); simpa [e0f] using this
    | idle => exact absurd rfl hs
  · rintro ⟨σ, τ⟩
    let pr : Slot M → Prop := fun s => match s with
      | orb f i => σ f i = true
      | fwd j => τ (j, true) = true
      | bwd j => τ (j, false) = true
      | idle => False
    classical
    let A : Finset (Slot M) := univ.filter pr
    have hA : ∀ s, s ∈ A ↔ pr s := fun s => by simp [A]
    have hi : idle ∉ A := fun h => (hA idle).1 h
    have fin : ∀ B : Cf M, (∀ s, s ≠ idle → (s ∈ B.1 ↔ pr s)) → e0f B = (σ, τ) := by
      intro B hB
      refine Prod.ext (funext fun f => funext fun i => ?_) (funext fun ⟨j, e⟩ => ?_)
      · have : orb f i ∈ B.1 ↔ σ f i = true := hB (orb f i) (by simp)
        simp only [e0f, this]; simp
      · cases e
        · have : bwd j ∈ B.1 ↔ τ (j, false) = true := hB (bwd j) (by simp)
          simp only [e0f, this]; simp
        · have : fwd j ∈ B.1 ↔ τ (j, true) = true := hB (fwd j) (by simp)
          simp only [e0f, this]; simp
    by_cases he : Even #A
    · exact ⟨⟨A, mem_filter.2 ⟨mem_univ _, he⟩⟩, fin _ fun s _ => hA s⟩
    · refine ⟨⟨insert idle A, mem_filter.2 ⟨mem_univ _, ?_⟩⟩, fin _ fun s hs => by simp only [mem_insert, hs, false_or]; exact hA s⟩
      rw [card_insert_of_notMem hi]; exact Nat.even_add_one.2 he

/-- The configurations as occupation numbers. -/
noncomputable def E0 : Cf M ≃ (Bool → Sp M) × (Dir 3 → Bool) := Equiv.ofBijective e0f e0f_bij

/-- Raising, lowering and turning. -/
def upm : Matrix Bool Bool ℂ := fun a b => if a = true ∧ b = false then 1 else 0
/-- The lowering matrix. -/
def dnm : Matrix Bool Bool ℂ := fun a b => if a = false ∧ b = true then 1 else 0
/-- From `ε` to `¬ ε`. -/
def flm (ε : Bool) : Matrix Bool Bool ℂ := fun a b => if a = !ε ∧ b = ε then 1 else 0

theorem upm_conj : upm.conjTranspose = dnm := by ext a b; cases a <;> cases b <;> simp [upm, dnm]
theorem dnm_conj : dnm.conjTranspose = upm := by ext a b; cases a <;> cases b <;> simp [upm, dnm]
theorem flm_conj (ε : Bool) : (flm ε).conjTranspose = flm (!ε) := by ext a b; cases a <;> cases b <;> cases ε <;> simp [flm]

/-- Toggling two orbitals, in occupation numbers: the general form of `rai` and `low`. -/
theorem tg_eq (f : Bool) (i : Fin M) (c : Dir 3) (e : Slot M) (he : e = if c.2 = true then fwd c.1 else bwd c.1) (x ε : Bool) :
    tg (fun A => decide (orb f i ∈ A) = x ∧ decide (e ∈ A) = ε) (orb f i) e
      = (site f (site i (flm x)) ⊗ₖ site c (flm ε)).submatrix E0 E0 := by
  have hoe : (orb f i : Slot M) ≠ e := by rw [he]; split_ifs <;> simp
  ext a' a
  have hE : ∀ a : Cf M, E0 a = e0f a := fun _ => rfl
  rw [submatrix_apply, kroneckerMap_apply, hE, hE]
  unfold flm
  rw [site_ind]
  have h1 : site f (site i fun a b : Bool => if a = !x ∧ b = x then (1 : ℂ) else 0) (e0f a').1 (e0f a).1
      = if (∀ y, y ≠ f → (e0f a').1 y = (e0f a).1 y) ∧ (∀ y, y ≠ i → (e0f a').1 f y = (e0f a).1 f y) ∧ ((e0f a').1 f i = !x ∧ (e0f a).1 f i = x) then 1 else 0 := by
    have : (site i fun a b : Bool => if a = !x ∧ b = x then (1 : ℂ) else 0) = fun η ζ : Sp M => if (∀ y, y ≠ i → η y = ζ y) ∧ (η i = !x ∧ ζ i = x) then 1 else 0 := by
      ext η ζ; rw [site_ind]; congr
    rw [this, site_ind]; congr
  rw [h1, ind_mul]; unfold tg
  refine if_congr ?_ rfl rfl
  have hc : ∀ (A : Cf M), (e0f A).2 c = decide (e ∈ A.1) := fun A => by rw [he]; unfold e0f; simp only; split_ifs <;> rfl
  have hne : ∀ (c' : Dir 3), c' ≠ c → ∀ A : Cf M, ∃ s : Slot M, s ≠ e ∧ s ≠ orb f i ∧ s ≠ idle ∧ (e0f A).2 c' = decide (s ∈ A.1) := by
    intro c' hc' A
    refine ⟨if c'.2 = true then fwd c'.1 else bwd c'.1, ?_, by split_ifs <;> simp, by split_ifs <;> simp, by unfold e0f; simp only; split_ifs <;> rfl⟩
    rw [he]; intro h; apply hc'
    rcases c' with ⟨k, u⟩; rcases c with ⟨k', u'⟩
    cases u <;> cases u' <;> simp_all
  constructor
  · rintro ⟨⟨p1, p2⟩, p3⟩
    have m : ∀ s, s ∈ a'.1 ↔ (s ∈ a.1 ↔ ¬ (s = orb f i ∨ s = e)) := fun s => by rw [p3, toggle_mem]
    refine ⟨⟨fun y hy => funext fun k => ?_, fun y hy => ?_, ?_, p1⟩, fun c' hc' => ?_, ?_, by rw [hc]; exact p2⟩
    · refine decide_eq_decide.2 ?_; rw [m]
      have : ¬ (orb y k = orb f i ∨ orb y k = e) := by rw [he]; rintro (h | h); · simp at h; exact hy h.1
                                                       · split_ifs at h
      exact ⟨fun h => h.2 this, fun h => ⟨fun _ => this, fun _ => h⟩⟩
    · refine decide_eq_decide.2 ?_; rw [m]
      have : ¬ (orb f y = orb f i ∨ orb f y = e) := by rw [he]; rintro (h | h); · simp at h; exact hy h
                                                       · split_ifs at h
      exact ⟨fun h => h.2 this, fun h => ⟨fun _ => this, fun _ => h⟩⟩
    · change decide (orb f i ∈ a'.1) = !x
      rw [← p1, ← decide_not]; refine decide_eq_decide.2 ?_; rw [m]; simp
    · obtain ⟨s, h1, h2, -, h3⟩ := hne c' hc' a
      obtain ⟨s', h1', h2', -, h3'⟩ := hne c' hc' a'
      have h4 : (e0f a').2 c' = decide ((if c'.2 = true then fwd c'.1 else bwd c'.1) ∈ a'.1) := by unfold e0f; simp only; split_ifs <;> rfl
      have h5 : (e0f a).2 c' = decide ((if c'.2 = true then fwd c'.1 else bwd c'.1) ∈ a.1) := by unfold e0f; simp only; split_ifs <;> rfl
      rw [h4, h5]; refine decide_eq_decide.2 ?_; rw [m]
      have h6 : ¬ ((if c'.2 = true then (fwd c'.1 : Slot M) else bwd c'.1) = orb f i ∨ (if c'.2 = true then (fwd c'.1 : Slot M) else bwd c'.1) = e) := by
        rintro (h | h)
        · split_ifs at h
        · rw [he] at h; apply hc'
          rcases c' with ⟨k, u⟩; rcases c with ⟨k', u'⟩
          cases u <;> cases u' <;> simp_all
      exact ⟨fun h => h.2 h6, fun h => ⟨fun _ => h6, fun _ => h⟩⟩
    · rw [hc, ← p2, ← decide_not]; refine decide_eq_decide.2 ?_; rw [m]; simp
  · rintro ⟨⟨q1, q2, q3, q4⟩, q5, q6, q7⟩
    rw [hc] at q6 q7
    refine ⟨⟨q4, q7⟩, cf_ext a'.2 (toggle_even a.1 a.2 _ _ hoe) fun s hs => ?_⟩
    rw [toggle_mem]
    by_cases s1 : s = orb f i
    · subst s1
      have : decide (orb f i ∈ a'.1) = !decide (orb f i ∈ a.1) := by have q := q3; rw [← q4] at q; exact q
      by_cases h : orb f i ∈ a.1 <;> simp_all
    by_cases s2 : s = e
    · subst s2
      have : decide (s ∈ a'.1) = !decide (s ∈ a.1) := by rw [q7]; exact q6
      by_cases h : s ∈ a.1 <;> simp_all
    have goal' : (s ∈ a'.1 ↔ s ∈ a.1) := by
      cases s with
      | orb f' k =>
        by_cases hf : f' = f
        · subst hf; exact decide_eq_decide.1 (q2 k fun h => s1 (by rw [h]))
        · exact decide_eq_decide.1 (congrFun (q1 f' hf) k)
      | fwd k =>
        have := q5 (k, true) (fun h => s2 (by rw [he, ← h]; rfl))
        simpa [e0f] using this
      | bwd k =>
        have := q5 (k, false) (fun h => s2 (by rw [he, ← h]; rfl))
        simpa [e0f] using this
      | idle => exact absurd rfl hs
    simp [goal', s1, s2]

end Vertex1
end Heat
