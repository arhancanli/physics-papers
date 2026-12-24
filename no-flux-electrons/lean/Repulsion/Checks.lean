/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.Sectors

/-!
# Integer vectors in the code, and the checks for the coupling and the anisotropy
`vk RT N i`: component `i` of a vector that lives on one sector; `RT` = table of the places (7 bits for every state, 0 = not in the sector), `N` = the components (44 bits each, shifted by `2^43`).
-/

open Matrix Finset GD EF
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace RB
open OpIneq (kf)

def dgt (N : ℕ) : ℕ → ℤ
  | 0 => 0
  | r + 1 => (((N >>> (44 * r)) % 2 ^ 44 : ℕ) : ℤ) - 2 ^ 43
def vk (RT N i : ℕ) : ℤ := dgt N ((RT >>> (7 * i)) % 128)
def azZ (p : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ := if i.testBit p = true then 0 else (-1) ^ pc (i % 2 ^ p) * f (i + 2 ^ p)
def adzZ (p : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ := if i.testBit p = true then (-1) ^ pc ((i - 2 ^ p) % 2 ^ p) * f (i - 2 ^ p) else 0
def KfZ (f : ℕ → ℤ) (i : ℕ) : ℤ := hops.foldr (fun h s => h.2.2 * adzZ h.1 (azZ h.2.1 f) i + s) (ud i * f i)
def sb (s : Bool) : ℕ := if s = true then 1 else 0
def ozZ (s : Bool) (f : ℕ → ℤ) (i : ℕ) : ℤ := 30 * azZ (sb s) f i - 5 * azZ (2 + sb s) f i - 5 * azZ (4 + sb s) f i - 6 * azZ (6 + sb s) f i - 6 * azZ (8 + sb s) f i
def sq1 : ℤ → ℤ
  | .ofNat n => ((n * n : ℕ) : ℤ)
  | .negSucc n => (((n + 1) * (n + 1) : ℕ) : ℤ)
theorem sq1_eq (x : ℤ) : sq1 x = x * x := by
  cases x with
  | ofNat n => simp [sq1]
  | negSucc n => simp only [sq1, Int.negSucc_eq]; push_cast; ring

/-- The energy of the trial vectors, in units `2^-34`. -/
def EN : ℤ := -1218994984428
/-- The table fits to the sector. -/
def supOK (RT k : ℕ) : Bool := (List.range 1024).all fun i => decide (ky i = k) || decide ((RT >>> (7 * i)) % 128 = 0)
/-- Trial vector: residual at most `2^-31`, norm² `1` up to `2^-36`, energy below `-567/8`. -/
def wOK (RT W : ℕ) (cs : List ℕ) : Bool := decide ((cs.map fun i => sq1 (2 ^ 34 * KfZ (vk RT W) i - EN * vk RT W i)).sum ≤ 2 ^ 86)
  && decide (2 ^ 80 - 2 ^ 44 ≤ (cs.map fun i => sq1 (vk RT W i)).sum) && decide ((cs.map fun i => sq1 (vk RT W i)).sum ≤ 2 ^ 80 + 2 ^ 44)
/-- Approximate eigenvectors: residual at most `2^-24`, norm at most `2^5`, energy above the gap `79/1000`. -/
def bOK (RT : ℕ) (cs : List ℕ) (L : List (ℕ × ℤ)) : Bool := L.all fun q => decide ((cs.map fun i => sq1 (2 ^ 34 * KfZ (vk RT q.1) i - (EN + q.2) * vk RT q.1 i)).sum ≤ 2 ^ 88)
  && decide ((cs.map fun i => sq1 (vk RT q.1 i)).sum ≤ 2 ^ 78) && decide (1357209665 ≤ q.2)
theorem bOK_append {RT : ℕ} {cs : List ℕ} {L M : List (ℕ × ℤ)} (h : bOK RT cs L = true) (k : bOK RT cs M = true) : bOK RT cs (L ++ M) = true := by
  unfold bOK at *; rw [List.all_append, h, k]; rfl
/-- The sum of the eigenvectors is the starting vector up to `2^-16`. -/
def dOK (RT : ℕ) (cs : List ℕ) (f : ℕ → ℤ) (L : List (ℕ × ℤ)) : Bool := decide ((cs.map fun i => sq1 (f i - 64 * (L.map fun q => vk RT q.1 i).sum)).sum ≤ 2 ^ 48)
/-- `∑ ⌊c_i c_j / (e_i + e_j)⌋`. -/
def flS (L : List (ℤ × ℤ)) : ℤ := (L.map fun a => (L.map fun b => a.1 * b.1 / (a.2 + b.2)).sum).sum

/-! ### What the integers mean -/
theorem az_c (p : ℕ) (f : ℕ → ℤ) : az p (fun i => ((f i : ℤ) : ℚ)) = fun i => ((azZ p f i : ℤ) : ℚ) := by
  funext i; unfold az azZ; split_ifs <;> push_cast <;> rfl
theorem adz_c (p : ℕ) (f : ℕ → ℤ) : adz p (fun i => ((f i : ℤ) : ℚ)) = fun i => ((adzZ p f i : ℤ) : ℚ) := by
  funext i; unfold adz adzZ; split_ifs <;> push_cast <;> rfl
theorem Kf_c (f : ℕ → ℤ) : Kf (fun i => ((f i : ℤ) : ℚ)) = fun i => ((KfZ f i : ℤ) : ℚ) := by
  funext i; unfold Kf KfZ
  generalize hops = l
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, List.foldr_cons, ih, az_c, adz_c]; push_cast; rfl
/-- The vector with integer components `f`. -/
def Vi (f : ℕ → ℤ) : Finset Orb5 → ℂ := Ve fun i => ((f i : ℤ) : ℚ)
theorem K_Vi (f : ℕ → ℤ) : (kk (kf blockV) : Mat Orb5) *ᵥ Vi f = Vi (KfZ f) := by unfold Vi; rw [K_Ve, Kf_c]
theorem dot_Vi (f g : ℕ → ℤ) : star (Vi f) ⬝ᵥ Vi g = ((∑ i ∈ range 1024, f i * g i : ℤ) : ℂ) := by
  unfold Vi; rw [Ve_dot, sum_range]; push_cast; rfl
theorem Vi_real (f : ℕ → ℤ) (S : Finset Orb5) : conj (Vi f S) = Vi f S := Ve_real _ S
theorem Vi_apply (f : ℕ → ℤ) (i : Fin 1024) : Vi f (eS i) = ((f i.val : ℤ) : ℂ) := by unfold Vi; rw [Ve_eS]; push_cast; rfl
theorem Vi_num {f : ℕ → ℤ} {k m : ℕ} (hf : ∀ i < 1024, ky i ≠ k → f i = 0) (hk : ∀ i : Fin 1024, ky i.val = k → pc i.val = m) (S : Finset Orb5) (h : Vi f S ≠ 0) : S.card = m := by
  obtain ⟨i, rfl⟩ := eS.surjective S
  rw [Vi_apply] at h
  rw [show (eS i).card = pc i.val from card_scN i]
  by_contra e; exact h (by rw [hf i.val i.isLt fun e' => e (hk i e')]; simp)
theorem vk_sup {RT k : ℕ} (h : supOK RT k = true) (N : ℕ) : ∀ i < 1024, ky i ≠ k → vk RT N i = 0 := fun i hi hk => by
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  unfold vk; rw [h1.resolve_left hk]; rfl
theorem KfZ_sup {f : ℕ → ℤ} {k : ℕ} (hf : ∀ i < 1024, ky i ≠ k → f i = 0) : ∀ i < 1024, ky i ≠ k → KfZ f i = 0 := fun i hi hk => by
  have h1 := congrFun (K_Vi f) (eS ⟨i, hi⟩)
  rw [Vi_apply, mulVec, dotProduct, sum_eS] at h1
  have h2 : ((KfZ f i : ℤ) : ℂ) = 0 := by
    rw [← h1]; refine sum_eq_zero fun j _ => ?_
    rw [k_code, Vi_apply]
    by_cases hj : ky j.val = k
    · rw [Kz_sec hi j.isLt fun e => hk (e.trans hj)]; simp
    · rw [hf _ j.isLt hj]; simp
  exact_mod_cast h2
/-- Sums over all states are sums over the list of the sector. -/
theorem sum_cs {k : ℕ} {cs : List ℕ} (hc : codesOK k cs = true) {f : ℕ → ℤ} (hf : ∀ i < 1024, ky i ≠ k → f i = 0) : ∑ i ∈ range 1024, f i = (cs.map f).sum := by
  obtain ⟨c1, c2⟩ := codesOK_sound hc
  rw [← List.sum_toFinset f c1, c2, Fk, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : ky i = k
  · rw [if_pos h]
  · rw [if_neg h, hf i (mem_range.1 hi) h]
theorem Vi_lin {ι : Type} (s : Finset ι) (x : ℤ) (f : ℕ → ℤ) (y : ι → ℤ) (g : ι → ℕ → ℤ) : Vi (fun i => x * f i + ∑ j ∈ s, y j * g j i) = (x : ℂ) • Vi f + ∑ j ∈ s, (y j : ℂ) • Vi (g j) := by
  funext S; unfold Vi Ve; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
theorem flS_low {L : List (ℤ × ℤ)} (h : ∀ a ∈ L, 0 < a.2) : ((flS L : ℤ) : ℝ) ≤ (L.map fun a => (L.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum).sum ∧
    (L.map fun a => (L.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum).sum ≤ ((flS L : ℤ) : ℝ) + (L.length : ℝ) * L.length := by
  have inner : ∀ a ∈ L, ∀ M : List (ℤ × ℤ), (∀ b ∈ M, 0 < b.2) → (((M.map fun b => a.1 * b.1 / (a.2 + b.2)).sum : ℤ) : ℝ) ≤ (M.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum ∧
      (M.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum ≤ (((M.map fun b => a.1 * b.1 / (a.2 + b.2)).sum : ℤ) : ℝ) + M.length := fun a ha M => by
    induction M with
    | nil => intro _; simp
    | cons b M ih =>
      intro hM
      obtain ⟨i1, i2⟩ := ih fun c hc => hM c (List.mem_cons_of_mem _ hc)
      have hp : 0 < a.2 + b.2 := add_pos (h a ha) (hM b List.mem_cons_self)
      have hp' : (0 : ℝ) < a.2 + b.2 := by exact_mod_cast hp
      have h1 : ((a.1 * b.1 / (a.2 + b.2) : ℤ) : ℝ) ≤ (a.1 : ℝ) * b.1 / (a.2 + b.2) := by
        rw [le_div_iff₀ hp']; exact_mod_cast Int.ediv_mul_le _ hp.ne'
      have h2 : (a.1 : ℝ) * b.1 / (a.2 + b.2) ≤ ((a.1 * b.1 / (a.2 + b.2) : ℤ) : ℝ) + 1 := by
        rw [div_le_iff₀ hp']; exact_mod_cast (Int.lt_ediv_add_one_mul_self (a.1 * b.1) hp).le
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.cast_add, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
  have outer : ∀ M : List (ℤ × ℤ), (∀ a ∈ M, a ∈ L) → (((M.map fun a => (L.map fun b => a.1 * b.1 / (a.2 + b.2)).sum).sum : ℤ) : ℝ) ≤ (M.map fun a => (L.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum).sum ∧
      (M.map fun a => (L.map fun b => (a.1 : ℝ) * b.1 / (a.2 + b.2)).sum).sum ≤ (((M.map fun a => (L.map fun b => a.1 * b.1 / (a.2 + b.2)).sum).sum : ℤ) : ℝ) + M.length * L.length := fun M => by
    induction M with
    | nil => intro _; simp
    | cons a M ih =>
      intro hM
      obtain ⟨i1, i2⟩ := ih fun c hc => hM c (List.mem_cons_of_mem _ hc)
      obtain ⟨j1, j2⟩ := inner a (hM a List.mem_cons_self) L h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      constructor <;> linarith
  exact outer L fun a ha => ha
end RB
#print axioms RB.flS_low
#print axioms RB.KfZ_sup
