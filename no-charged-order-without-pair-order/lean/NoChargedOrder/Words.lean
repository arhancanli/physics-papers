/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.State

/-!
# Words in the electron operators

A product of creation and annihilation operators of electrons is, up to a sign, `u ⊗ v` with the letters of the up and of the down electrons
(`we_eq`).  `mirror`: `|⟨word⟩|² ≤ ⟨u'⟩ ⟨v'⟩`, where `u', v'` are the words with on-site pairs in the place of the electrons.
`one_electron`, `electron_pair` are the first two inequalities of the paper.  `G_le_one`, `G_symm`: `0 ≤ G(y,x) = G(x,y) ≤ 1`.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker ComplexOrder

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- A word in the electron operators: `(x, σ, true)` stands for `c*_{xσ}`, `(x, σ, false)` for `c_{xσ}`. -/
abbrev EWord (Λ : Type) := List (Λ × Spin × Bool)

/-- One letter. -/
def el (p : Λ × Spin × Bool) : Matrix (Conf Λ) (Conf Λ) ℂ := if p.2.2 then (cE p.1 p.2.1)ᴴ else cE p.1 p.2.1

/-- The product of the letters. -/
def we (l : EWord Λ) : Matrix (Conf Λ) (Conf Λ) ℂ := (l.map el).prod

/-- The letters with spin `s`, in their order. -/
def proj (s : Spin) : EWord Λ → Word Λ
  | [] => []
  | p :: l => if p.2.1 = s then (p.1, p.2.2) :: proj s l else proj s l

omit [LinearOrder Λ] [Fintype Λ] in
theorem proj_append (s : Spin) (l l' : EWord Λ) : proj s (l ++ l') = proj s l ++ proj s l' := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.cons_append, proj, proj, ih]; split_ifs <;> rfl

theorem we_append (l l' : EWord Λ) : we (l ++ l') = we l * we l' := by simp [we]

theorem we_eq (l : EWord Λ) : ∃ e : ℂ, ‖e‖ = 1 ∧ we l = e • ((par ^ (proj .dn l).length * w1 (proj .up l)) ⊗ₖ w1 (proj .dn l)) := by
  induction l with
  | nil => exact ⟨1, by simp, by simp [we, proj, w1, one_kronecker_one]⟩
  | cons p l ih =>
    obtain ⟨e, he, ih⟩ := ih
    obtain ⟨x, s, c⟩ := p
    have h0 : we ((x, s, c) :: l) = el (x, s, c) * we l := by simp [we]
    cases s
    · have h1 : proj .up ((x, .up, c) :: l) = (x, c) :: proj .up l := by simp [proj]
      have h2 : proj .dn ((x, .up, c) :: l) = proj .dn l := by simp [proj]
      have h3 : w1 ((x, c) :: proj .up l) = (if c then fc x else fa x) * w1 (proj .up l) := by simp [w1]
      have h4 : el (x, .up, c) = (if c then fc x else fa x) ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) := by
        cases c
        · simp [el, cE]
        · simp only [el, if_true]; exact dE_up x
      have h5 : par * (if c then fc x else fa x) + (if c then fc x else fa x) * par = 0 := by
        cases c
        · simpa using par_fa x
        · simpa using par_fc x
      refine ⟨e * (-1) ^ (proj .dn l).length, by rw [norm_mul, he]; simp, ?_⟩
      rw [h0, h1, h2, h3, h4, ih, mul_smul_comm, ← mul_kronecker_mul, one_mul, ← mul_assoc, par_pow _ _ h5, smul_mul_assoc, smul_kronecker,
        smul_smul, mul_assoc]
    · have h1 : proj .up ((x, .dn, c) :: l) = proj .up l := by simp [proj]
      have h2 : proj .dn ((x, .dn, c) :: l) = (x, c) :: proj .dn l := by simp [proj]
      have h3 : w1 ((x, c) :: proj .dn l) = (if c then fc x else fa x) * w1 (proj .dn l) := by simp [w1]
      have h4 : el (x, .dn, c) = par ⊗ₖ (if c then fc x else fa x) := by
        cases c
        · simp [el, cE]
        · simp only [el, if_true]; exact dE_dn x
      refine ⟨e, he, ?_⟩
      rw [h0, h1, h2, h3, h4, ih, mul_smul_comm, ← mul_kronecker_mul, List.length_cons, pow_succ', mul_assoc]

/-- As many creation as annihilation operators. -/
def Bal (l : Word Λ) : Prop := nc l = na l

variable {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ)
include h

theorem trace_rho_real : trace (ρ) = ((trace (ρ)).re : ℂ) ∧ 0 < (trace (ρ)).re := by
  have h2 := (trace_pos h)
  rw [Complex.lt_def] at h2
  simp only [Complex.zero_re, Complex.zero_im] at h2
  exact ⟨by apply Complex.ext <;> simp [← h2.2], h2.1⟩

/-- **Electrons are bounded by on-site pairs** (positivity under the exchange of the spins). -/
theorem mirror (l : EWord Λ) (hu : Bal (proj .up l)) (hd : Bal (proj .dn l)) :
    ‖avg ρ (we l)‖ ^ 2 ≤ (avg ρ (w2 (proj .up l))).re * (avg ρ (w2 (proj .dn l))).re := by
  obtain ⟨e, he, hl⟩ := we_eq l
  have hlen : (proj .dn l).length = 2 * nc (proj .dn l) := by have := len_eq (proj .dn l); unfold Bal at hd; omega
  have hp : (par : Matrix (Finset Λ) (Finset Λ) ℂ) ^ (proj .dn l).length = 1 := by rw [hlen, pow_mul, sq, par_sq, one_pow]
  rw [hp, one_mul] at hl
  obtain ⟨z1, z2⟩ := trace_rho_real h
  set z := (trace (ρ)).re
  have key := (h.mp _ _ (w1_real (proj .up l)) (w1_real (proj .dn l))).2
  rw [hl, word_eq _ hu, word_eq _ hd, avg_smul, norm_mul, he, one_mul, avg, avg, avg, z1, norm_div, Complex.div_ofReal_re, Complex.div_ofReal_re,
    div_pow, div_mul_div_comm, Complex.norm_real, Real.norm_of_nonneg z2.le, ← sq]
  gcongr

/-- One electron: `|⟨c*_{yσ} c_{xσ}⟩|² ≤ G(y,x)`. -/
theorem one_electron (y x : Λ) (s : Spin) : ‖avg ρ ((cE y s)ᴴ * cE x s)‖ ^ 2 ≤ G ρ y x := by
  have e : (cE y s)ᴴ * cE x s = we [(y, s, true), (x, s, false)] := by simp [we, el]
  have g : w2 [(y, true), (x, false)] = (b y)ᴴ * b x := by simp [w2, pc_dE, pa_cE]
  have o : w2 ([] : Word Λ) = 1 := by simp [w2]
  have hb : Bal [(y, true), (x, false)] := rfl
  have hn : Bal ([] : Word Λ) := rfl
  rw [e]
  cases s
  · have := mirror h [(y, .up, true), (x, .up, false)] (by simpa [proj] using hb) (by simpa [proj] using hn)
    simpa [proj, g, o, avg_one h, G] using this
  · have := mirror h [(y, .dn, true), (x, .dn, false)] (by simpa [proj] using hn) (by simpa [proj] using hb)
    simpa [proj, g, o, avg_one h, G] using this

/-- A pair of electrons of opposite spin on any two sites: `|⟨c*_{y↑} c*_{y'↓} c_{x'↓} c_{x↑}⟩|² ≤ G(y,x) G(y',x')`. -/
theorem electron_pair (y y' x' x : Λ) :
    ‖avg ρ ((cE y .up)ᴴ * (cE y' .dn)ᴴ * cE x' .dn * cE x .up)‖ ^ 2 ≤ G ρ y x * G ρ y' x' := by
  have e : (cE y .up)ᴴ * (cE y' .dn)ᴴ * cE x' .dn * cE x .up = we [(y, .up, true), (y', .dn, true), (x', .dn, false), (x, .up, false)] := by
    simp [we, el, mul_assoc]
  have g : ∀ y x : Λ, w2 [(y, true), (x, false)] = (b y)ᴴ * b x := fun y x => by simp [w2, pc_dE, pa_cE]
  have := mirror h [(y, .up, true), (y', .dn, true), (x', .dn, false), (x, .up, false)] (by simp [proj, Bal, nc, na]) (by simp [proj, Bal, nc, na])
  rw [e]
  simpa [proj, g, G] using this

/-! ### `0 ≤ G ≤ 1` -/

theorem avg_star_mul (X : Matrix (Conf Λ) (Conf Λ) ℂ) : 0 ≤ (avg ρ (Xᴴ * X)).re := by
  obtain ⟨E, e⟩ := h.root
  obtain ⟨z1, z2⟩ := trace_rho_real h
  have h1 : trace (ρ * (Xᴴ * X)) = trace ((X * E)ᴴ * (X * E)) := by
    rw [conjTranspose_mul, e, mul_assoc E, trace_mul_comm E]
    simp only [mul_assoc]
  have h2 : 0 ≤ trace ((X * E)ᴴ * (X * E)) := (posSemidef_conjTranspose_mul_self _).trace_nonneg
  rw [avg, z1, Complex.div_ofReal_re, h1]
  rw [Complex.le_def] at h2
  exact div_nonneg h2.1 z2.le

theorem G_symm (y x : Λ) : G ρ y x = G ρ x y := by
  have hr : ρᴴ = ρ := h.psd.1
  have h1 : trace (ρ * ((b y)ᴴ * b x)) = star (trace (ρ * ((b x)ᴴ * b y))) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hr, trace_mul_comm]
  obtain ⟨z1, z2⟩ := trace_rho_real h
  rw [G, G, avg, avg, z1, Complex.div_ofReal_re, Complex.div_ofReal_re, h1]
  simp

theorem G_diag_le (x : Λ) : G ρ x x ≤ 1 := by
  have h0 : b x * (b x)ᴴ * b x = b x := by
    have e1 : b x * (b x)ᴴ * b x = (par * fa x * (-(par * fc x)) * (par * fa x)) ⊗ₖ (fa x * fc x * fa x) := by
      rw [← pc_dE, ← pa_cE, pa_eq, pc_eq]
      rw [show -((par * fc x) ⊗ₖ fc x) = (-(par * fc x)) ⊗ₖ fc x by ext i j; simp [kroneckerMap_apply], ← mul_kronecker_mul, ← mul_kronecker_mul]
    have e2 : fa x * fc x * fa x = fa x := by
      have h1 := fa_fc x x
      rw [if_pos rfl] at h1
      have h2 : fa x * fa x = 0 := by
        have := fa_fa x x
        rw [← two_smul ℂ] at this
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      rw [eq_sub_of_add_eq h1, sub_mul, one_mul, mul_assoc, h2, mul_zero, sub_zero]
    have e3 : par * fa x * (-(par * fc x)) * (par * fa x) = par * fa x := by
      have h1 : fa x * par = -(par * fa x) := eq_neg_of_add_eq_zero_right (par_fa x)
      have h2 : fc x * par = -(par * fc x) := eq_neg_of_add_eq_zero_right (par_fc x)
      calc par * fa x * (-(par * fc x)) * (par * fa x) = -(par * (fa x * par) * (fc x * par) * fa x) := by noncomm_ring
        _ = -(par * par * fa x * (par * fc x) * fa x) := by rw [h1, h2]; noncomm_ring
        _ = -(fa x * par * fc x * fa x) := by rw [par_sq]; noncomm_ring
        _ = par * (fa x * fc x * fa x) := by rw [h1]; noncomm_ring
        _ = _ := by rw [e2]
    rw [e1, e2, e3, ← pa_eq, pa_cE]
  have h1 := avg_star_mul h (1 - (b x)ᴴ * b x)
  have h2 : (1 - (b x)ᴴ * b x)ᴴ * (1 - (b x)ᴴ * b x) = 1 + (-1 : ℂ) • ((b x)ᴴ * b x) := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose, sub_mul, one_mul, mul_sub, mul_one,
      show (b x)ᴴ * b x * ((b x)ᴴ * b x) = (b x)ᴴ * (b x * (b x)ᴴ * b x) by simp only [mul_assoc], h0, sub_self, sub_zero, neg_one_smul,
      sub_eq_add_neg]
  rw [h2, avg_add, avg_smul, avg_one h, avg_pair h] at h1
  simp at h1
  linarith

theorem G_le_one (y x : Λ) : G ρ y x ≤ 1 := by
  have h1 := avg_star_mul h (b y - b x)
  have h2 : (b y - b x)ᴴ * (b y - b x) = (b y)ᴴ * b y + (b x)ᴴ * b x + (-1 : ℂ) • ((b y)ᴴ * b x) + (-1 : ℂ) • ((b x)ᴴ * b y) := by
    rw [conjTranspose_sub]; simp only [neg_one_smul]; noncomm_ring
  rw [h2, avg_add, avg_add, avg_add, avg_smul, avg_smul, avg_pair h, avg_pair h, avg_pair h, avg_pair h] at h1
  have h3 := G_symm h y x
  have h4 := G_diag_le h y
  have h5 := G_diag_le h x
  simp at h1
  linarith

end NoChargedOrder
