import KagomeGap.WinForm
import KagomeGap.WinKer
import KagomeGap.WinCf
import KagomeGap.ValLo

/-! **The kernel of `ZT` is a positive sum of `form`s**. A leg of `form` that is cut in the state (a step at the rim of the patch)
is a sum over two fixed labels; the factors `1/√2` go into one factor `Dm` of the label, a phase for the mirror image. -/

namespace KagomeGap.Kagome
open Finset KagomeFront ComplexConjugate

noncomputable def dl (γ : ℂ) (x : Fin 3) : ℂ := if x = 0 then γ⁻¹ else 1
theorem three : ∀ A : Fin 3, A = 0 ∨ A = 1 ∨ A = 2 := by decide

section
variable {γ : ℂ} {r : ℝ}
theorem gs_dl (g0 : γ ≠ 0) {s : Fin 3} (hs : s ≠ 0) (A x : Fin 3) : (gs s A x : ℂ) * (gp γ A * dl γ x) = gs s A x := by
  unfold gs; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [gp, dl, hs]
    · simp [gp, dl, hs, g0]
  · simp
theorem gee_dl (g0 : γ ≠ 0) (A B x y : Fin 3) : gp γ A * gp (conj γ) B * (dl γ x * conj (dl γ y)) * (gee A x B y : ℂ) = gee A x B y := by
  have g0' : conj γ ≠ 0 := by simpa using g0
  have c : conj (dl γ y) = dl (conj γ) y := by unfold dl; split_ifs <;> simp
  have a1 := gs_dl g0 (s := 1) (by decide) A x
  have a2 := gs_dl g0 (s := 2) (by decide) A x
  have b1 := gs_dl g0' (s := 1) (by decide) B y
  have b2 := gs_dl g0' (s := 2) (by decide) B y
  rw [c]; unfold gee; push_cast
  linear_combination (gs 1 B y * (gp (conj γ) B * dl (conj γ) y) : ℂ) * a1 + (gs 1 A x : ℂ) * b1 + (gs 2 B y * (gp (conj γ) B * dl (conj γ) y) : ℂ) * a2 + (gs 2 A x : ℂ) * b2
theorem gs_two (g : ℂ) {s : Fin 3} (hs : s ≠ 0) (A x : Fin 3) : (gs s A x : ℂ) * (gp g A * gp g x) = gs s A x * g := by
  unfold gs; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [gp, hs]
  · simp
theorem gee_two (hc : γ * conj γ * (√2 : ℂ) = 1) (A₁ A₀ B₁ B₀ : Fin 3) : (√2 : ℂ) * ((gp γ A₁ * gp (conj γ) B₁) * (gp γ A₀ * gp (conj γ) B₀) * (gee A₁ A₀ B₁ B₀ : ℂ)) = gee A₁ A₀ B₁ B₀ := by
  have a1 := gs_two γ (s := 1) (by decide) A₁ A₀
  have a2 := gs_two γ (s := 2) (by decide) A₁ A₀
  have b1 := gs_two (conj γ) (s := 1) (by decide) B₁ B₀
  have b2 := gs_two (conj γ) (s := 2) (by decide) B₁ B₀
  unfold gee; push_cast
  linear_combination (√2 : ℂ) * (gs 1 B₁ B₀ * (gp (conj γ) B₁ * gp (conj γ) B₀) : ℂ) * a1 + (√2 : ℂ) * (gs 1 A₁ A₀ : ℂ) * γ * b1 +
    (√2 : ℂ) * (gs 2 B₁ B₀ * (gp (conj γ) B₁ * gp (conj γ) B₀) : ℂ) * a2 + (√2 : ℂ) * (gs 2 A₁ A₀ : ℂ) * γ * b2 + ((gs 1 A₁ A₀ : ℂ) * gs 1 B₁ B₀ + (gs 2 A₁ A₀ : ℂ) * gs 2 B₁ B₀) * hc

/-- a cut end: equal values, and `2 r` if it is not used -/
def ce (r : ℝ) (A B : Fin 3) : ℝ := if A = B then (if A = 0 then 2 * r else 1) else 0
theorem om_ce (h : γ * conj γ * (67 / 64) * (2 * (r : ℂ)) = 1) (A B : Fin 3) : (2 * (r : ℂ)) * (gp γ A * gp (conj γ) B * (om A B : ℂ)) = ce r A B := by
  unfold om ce
  by_cases e : A = B
  · subst e
    by_cases z : A = 0
    · subst z; simp [gp]
    · simp only [gp, if_neg z, if_true]; push_cast; linear_combination h
  · simp [e]
theorem rim_ce (hc : γ * conj γ * (√2 : ℂ) = 1) (A B : Fin 3) : (4 * (√2 : ℂ)) * (gp γ A * gp (conj γ) B * (gee A 0 B 0 : ℂ)) + 8 * (r : ℂ) * (gp γ A * gp (conj γ) B * (gee A 1 B 1 : ℂ)) = 4 * ce r A B := by
  rcases three A with rfl | rfl | rfl <;> rcases three B with rfl | rfl | rfl <;> simp [gp, gee, gs, ce] <;> first | ring1 | linear_combination 4 * hc
end

theorem sum_c2 (r : ℝ) (A B : Bool → Fin 3) : (∑ i : Fin 3, ((if A = B ∧ (if A true = 0 then 1 else 0) + (if A false = 0 then 1 else 0) = i.val then 2 ^ i.val else 0 : ℕ) : ℝ) * r ^ i.val) = ce r (A true) (B true) * ce r (A false) (B false) := by
  have ab : A = B ↔ A true = B true ∧ A false = B false := ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => funext fun b => by cases b; exacts [h.2, h.1]⟩
  unfold ce; rw [Fin.sum_univ_three]
  by_cases h1 : A true = B true <;> by_cases h0 : A false = B false <;> by_cases z1 : A true = 0 <;> by_cases z0 : A false = 0 <;> simp [ab, h1, h0, z1, z0] <;> simp_all <;> ring
theorem sum_c1 (r : ℝ) (A B : Fin 3) : (∑ i : Fin 3, ((if A = B ∧ (if A = 0 then 1 else 0) = i.val then 4 * 2 ^ i.val else 0 : ℕ) : ℝ) * r ^ i.val) = 4 * ce r A B := by
  unfold ce; rw [Fin.sum_univ_three]
  by_cases h1 : A = B <;> by_cases z1 : A = 0 <;> simp [h1, z1] <;> simp_all <;> ring
theorem sum_o (r : ℝ) (n : ℕ) : (∑ i : Fin 3, ((if i = 0 then n else 0 : ℕ) : ℝ) * r ^ i.val) = n := by rw [Fin.sum_univ_three]; simp

theorem sum0 (D : ℂ) (Q : Fin 3 → ℂ) : ∑ j : Fin 3, ((if j = 0 then 1 else 0 : ℝ) : ℂ) * D * Q j = D * Q 0 := by rw [Fin.sum_univ_three]; simp
theorem sumR (a b : ℝ) (D : ℂ) (Q : Fin 3 → ℂ) : ∑ j : Fin 3, ((if j = 0 then a else if j = 1 then b else 0 : ℝ) : ℂ) * D * Q j = a * D * Q 0 + b * D * Q 1 := by rw [Fin.sum_univ_three]; simp

theorem prodR {ι : Type*} [Fintype ι] (k d e Q : ι → ℂ) : ∏ s, k s * (d s * conj (e s)) * Q s = (∏ s, k s) * ((∏ s, d s) * conj (∏ s, e s)) * ∏ s, Q s := by
  rw [map_prod, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]

namespace Mt
variable {X : List Win.Tri} {T : Finset Tri} {rev : Bool} (m : Mt X T rev)

theorem leg_e (s : Site) (b : Bool) (h : nb s b ∈ T) : (∀ h', KagomeFront.side X h' = KagomeFront.side X (m.e s b h) → h' = m.e s b h) ↔ nb s (!b) ∉ T := by
  constructor
  · intro H k
    have q := H (m.e s (!b) k) (m.inj _ _ ((m.G_e _ _ _).trans (m.G_e _ _ _).symm))
    have := congrArg (fun t : ↥T × Fin 3 => t.1.1.up) (m.φ.symm.injective q)
    dsimp only at this; rw [nb_up, nb_up] at this; cases b <;> cases this
  · intro H h' q
    obtain ⟨b', hb, e1⟩ := m.end_of h' (s := s) (by rw [q]; exact m.G_e s b h)
    have : b' = b := by by_contra n; exact H (by rw [← show b' = !b by cases b <;> cases b' <;> simp_all]; exact hb)
    subst this; exact e1

/-- what the lists of cut steps and the cut steps of the state have to do with each other; `M₀`: the legs are cut in `M₀` as in `M` -/
structure Cu (C C' : List Win.Step) (M M₀ : Finset Site) : Prop where
  sub : ∀ c ∈ C, c ∈ C'
  two : ∀ h h', h ≠ h' → KagomeFront.side X h = KagomeFront.side X h' → (KagomeFront.side X h ∈ C' ↔ m.G (KagomeFront.side X h) ∈ M)
  cut : ∀ h, KagomeFront.side X h ∈ C' → m.G (KagomeFront.side X h) ∈ M
  one : ∀ h, (∀ h', KagomeFront.side X h' = KagomeFront.side X h → h' = h) → KagomeFront.side X h ∈ C' → KagomeFront.side X h ∈ C
  leg : ∀ s ∈ legs T, (s ∈ M ↔ s ∈ M₀)

open Classical in
/-- the label of `form`: at the legs that are cut in the state the fixed label `t` -/
noncomputable def xl (C : List Win.Step) (M₀ : Finset Site) (μ : All T) (t : ↥(sites T) → Fin 3) : {h // Leg X C h} → Fin 3 := fun h =>
  if m.G (KagomeFront.side X h.1) ∈ M₀ then t ⟨_, m.mem_s h.1⟩ else cd (ex μ (m.G (KagomeFront.side X h.1)))
/-- a leg of `form` that is cut in the state -/
def Rim (C : List Win.Step) (M₀ : Finset Site) (s : Site) : Prop := s ∈ legs T ∧ s ∈ M₀ ∧ ∃ h, m.G (KagomeFront.side X h) = s ∧ KagomeFront.side X h ∉ C
open Classical in
noncomputable def kL (r : ℝ) (C : List Win.Step) (M₀ : Finset Site) (s : Site) (j : Fin 3) : ℝ := if m.Rim C M₀ s then (if j = 0 then 4 * √2 else if j = 1 then 8 * r else 0) else if j = 0 then 1 else 0
open Classical in
noncomputable def dS (γ : ℂ) (T : Finset Tri) (M₀ : Finset Site) (μ : All T) (s : Site) : ℂ := if s ∈ legs T ∧ s ∉ M₀ then dl γ (cd (ex μ s)) else 1

theorem kL_nonneg {r : ℝ} (hr : 0 ≤ r) (C : List Win.Step) (M₀ : Finset Site) (s : Site) (j : Fin 3) : 0 ≤ m.kL r C M₀ s j := by
  unfold kL; split_ifs <;> positivity

open Classical in
/-- **one step**: the factor of `ZT` is a positive multiple of the factor of `form`, summed over the labels `j` of a leg that is cut in the state -/
theorem site_eq {γ : ℂ} {r : ℝ} (hr : 0 < r) (hc : γ * conj γ * (√2 : ℂ) = 1) (h6 : γ * conj γ * (67 / 64) * (2 * (r : ℂ)) = 1) {C C' : List Win.Step} {M M₀ : Finset Site} (cu : m.Cu C C' M M₀) (s : ↥(sites T)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (μ ν : All T), (s.1 ∈ legs T → s.1 ∈ M₀ → ex μ s = none ∧ ex ν s = none) → ∀ a b : ↥T → Fin 3 → Fin 3,
      (Ps r T M s (ex μ s) (ex ν s) (en a s) (en b s) : ℂ) = κ * ∑ j, (m.kL r C M₀ s j : ℂ) * (dS γ T M₀ μ s * conj (dS γ T M₀ ν s)) *
        ((∏ β, gp γ (en a s β) * gp (conj γ) (en b s β)) * (((∏ β, if h : nb s.1 β ∈ T then (if Leg X C (m.e s β h) then gee (en a s β) (if s.1 ∈ M₀ then j else cd (ex μ s)) (en b s β) (if s.1 ∈ M₀ then j else cd (ex ν s))
          else if KagomeFront.side X (m.e s β h) ∈ C' then om (en a s β) (en b s β) else 1) else 1 : ℝ) : ℂ) * (m.Pf C' a b s : ℂ))) := by
  obtain ⟨s, hs⟩ := s
  have g0 : γ ≠ 0 := by rintro rfl; simp at hc
  have out : ∀ (a : ↥T → Fin 3 → Fin 3) b, nb s b ∉ T → en a s b = 0 := fun a b h => dif_neg h
  by_cases h1 : nb s true ∈ T ∧ nb s false ∈ T
  · -- both triangles are there
    obtain ⟨h1, h0⟩ := h1
    have nl : s ∉ legs T := not_leg fun b => by cases b; exacts [h0, h1]
    have L : ∀ β (h : nb s β ∈ T), ¬Leg X C (m.e s β h) := fun β h l => (m.leg_e s β h).1 l.2 (by cases β; exacts [h1, h0])
    have ne : m.e s true h1 ≠ m.e s false h0 := fun q => by
      have := congrArg (fun t : ↥T × Fin 3 => t.1.1.up) (m.φ.symm.injective q)
      dsimp only at this; rw [nb_up, nb_up] at this; cases this
    have se : KagomeFront.side X (m.e s true h1) = KagomeFront.side X (m.e s false h0) := m.inj _ _ ((m.G_e _ _ _).trans (m.G_e _ _ _).symm)
    have i1 : KagomeFront.side X (m.e s true h1) ∈ C' ↔ s ∈ M := by rw [cu.two _ _ ne se, m.G_e]
    have i0 : KagomeFront.side X (m.e s false h0) ∈ C' ↔ s ∈ M := by rw [← se]; exact i1
    have k0 : ∀ j, m.kL r C M₀ s j = if j = 0 then 1 else 0 := fun j => if_neg fun q => nl q.1
    have d0 : ∀ μ, dS γ T M₀ μ s = 1 := fun μ => if_neg fun q => nl q.1
    by_cases hM : s ∈ M
    · refine ⟨2 * r * (2 * r), by positivity, fun μ ν _ a b => ?_⟩
      rw [Ps_cf hs]
      simp only [k0, d0, h1, h0, hM, decide_true, cf_c2, Fintype.prod_bool, dif_pos, L, if_false, i1, i0, if_true, Pf, and_self, not_true_eq_false]
      rw [sum_c2, sum0]
      have o1 := om_ce h6 (en a s true) (en b s true)
      have o0 := om_ce h6 (en a s false) (en b s false)
      push_cast
      rw [← o1, ← o0]; simp only [map_one]; ring
    · refine ⟨√2, by positivity, fun μ ν _ a b => ?_⟩
      rw [Ps_cf hs]
      simp only [k0, d0, h1, h0, hM, decide_true, decide_false, cf_o2, Fintype.prod_bool, dif_pos, L, if_false, i1, i0, if_true, Pf, and_self, not_false_eq_true]
      rw [sum_o, geN_gee, sum0]
      have o := gee_two hc (en a s true) (en a s false) (en b s true) (en b s false)
      refine o.symm.trans ?_
      push_cast; simp only [map_one]; ring
  · -- one triangle is there
    obtain ⟨b, hb, hb'⟩ : ∃ b, nb s b ∈ T ∧ nb s (!b) ∉ T := by
      rcases mem_sites'.1 hs with q | q
      · exact ⟨true, q, fun k => h1 ⟨q, k⟩⟩
      · exact ⟨false, q, fun k => h1 ⟨k, q⟩⟩
    have lT : s ∈ legs T := leg_out hs hb'
    have pb : ∀ {R : Type} [CommMonoid R] (F : Bool → R), F (!b) = 1 → ∏ β, F β = F b := fun F q => by
      rw [Fintype.prod_bool]; cases b
      · rw [show F true = 1 from q, one_mul]
      · rw [show F false = 1 from q, mul_one]
    have P1 : ∀ a b', m.Pf C' a b' s = 1 := fun a b' => dif_neg h1
    have u1 := (m.leg_e s b hb).2 hb'
    have pg : ∀ a b' : ↥T → Fin 3 → Fin 3, ∏ β, gp γ (en a s β) * gp (conj γ) (en b' s β) = gp γ (en a s b) * gp (conj γ) (en b' s b) := fun a b' =>
      pb (fun β => gp γ (en a s β) * gp (conj γ) (en b' s β)) (by rw [out a _ hb', out b' _ hb']; simp [gp])
    have cc : ∀ M' l l' (A B : Bool → Fin 3) i, cf M' (decide (nb s true ∈ T)) (decide (nb s false ∈ T)) l l' A B i = cf M' b (!b) l l' A B i := fun M' l l' A B i => by
      cases b
      · have e1 : decide (nb s true ∈ T) = false := decide_eq_false hb'
        have e0 : decide (nb s false ∈ T) = true := decide_eq_true hb
        rw [e1, e0]; rfl
      · have e1 : decide (nb s true ∈ T) = true := decide_eq_true hb
        have e0 : decide (nb s false ∈ T) = false := decide_eq_false hb'
        rw [e1, e0]; rfl
    by_cases hC : KagomeFront.side X (m.e s b hb) ∈ C
    · -- cut by the list
      have hM : s ∈ M := by have := cu.cut _ (cu.sub _ hC); rwa [m.G_e] at this
      have hM₀ := (cu.leg s lT).1 hM
      have nr : ¬m.Rim C M₀ s := by
        rintro ⟨-, -, h, e1, e2⟩
        exact e2 (by rw [m.inj h (m.e s b hb) (e1.trans (m.G_e _ _ _).symm)]; exact hC)
      have k0 : ∀ j, m.kL r C M₀ s j = if j = 0 then 1 else 0 := fun j => if_neg nr
      have d0 : ∀ μ, dS γ T M₀ μ s = 1 := fun μ => if_neg fun q => q.2 hM₀
      refine ⟨4 * (2 * r), by positivity, fun μ ν no a b' => ?_⟩
      obtain ⟨n1, n2⟩ := no lT hM₀
      dsimp only at n1 n2 ⊢
      rw [Ps_cf hs, n1, n2, decide_eq_true hM, sum_congr rfl fun i _ => by rw [cc, cf_c1 b _ _ i (out a _ hb') (out b' _ hb')], sum_c1, pg]
      have w : ∀ j : Fin 3, (∏ β, if h : nb s β ∈ T then (if Leg X C (m.e s β h) then gee (en a s β) (if s ∈ M₀ then j else cd none) (en b' s β) (if s ∈ M₀ then j else cd none)
          else if KagomeFront.side X (m.e s β h) ∈ C' then om (en a s β) (en b' s β) else 1) else 1 : ℝ) = om (en a s b) (en b' s b) := fun j => by
        rw [pb _ (dif_neg hb'), dif_pos hb, if_neg fun l => l.1 hC, if_pos (cu.sub _ hC)]
      simp only [w, k0, d0, P1]
      rw [sum0]
      have o := om_ce h6 (en a s b) (en b' s b)
      push_cast; rw [← o]; simp only [map_one]; ring
    · have Lg : Leg X C (m.e s b hb) := ⟨hC, u1⟩
      have w : ∀ (μ ν : All T) (a b' : ↥T → Fin 3 → Fin 3) (j : Fin 3), (∏ β, if h : nb s β ∈ T then (if Leg X C (m.e s β h) then gee (en a s β) (if s ∈ M₀ then j else cd (ex μ s)) (en b' s β) (if s ∈ M₀ then j else cd (ex ν s))
          else if KagomeFront.side X (m.e s β h) ∈ C' then om (en a s β) (en b' s β) else 1) else 1 : ℝ) = gee (en a s b) (if s ∈ M₀ then j else cd (ex μ s)) (en b' s b) (if s ∈ M₀ then j else cd (ex ν s)) := fun μ ν a b' j => by
        rw [pb _ (dif_neg hb'), dif_pos hb, if_pos Lg]
      by_cases hM : s ∈ M
      · -- a leg at the rim
        have hM₀ := (cu.leg s lT).1 hM
        have k0 : ∀ j, m.kL r C M₀ s j = if j = 0 then 4 * √2 else if j = 1 then 8 * r else 0 := fun j => if_pos ⟨lT, hM₀, _, m.G_e s b hb, hC⟩
        have d0 : ∀ μ, dS γ T M₀ μ s = 1 := fun μ => if_neg fun q => q.2 hM₀
        refine ⟨1, one_pos, fun μ ν no a b' => ?_⟩
        obtain ⟨n1, n2⟩ := no lT hM₀
        dsimp only at n1 n2 ⊢
        have q : Ps r T M s (ex μ s) (ex ν s) (en a s) (en b' s) = 4 * ce r (en a s b) (en b' s b) := by
          rw [Ps_cf hs, n1, n2, decide_eq_true hM, sum_congr rfl fun i _ => by rw [cc, cf_c1 b _ _ i (out a _ hb') (out b' _ hb')], sum_c1]
        rw [q]
        simp only [w]
        simp only [k0, d0, P1, pg, hM₀, if_true]
        rw [sumR]
        have o := rim_ce (r := r) hc (en a s b) (en b' s b)
        push_cast; rw [← o]; simp only [map_one]; ring
      · -- an open leg
        have hM₀ : s ∉ M₀ := fun q => hM ((cu.leg s lT).2 q)
        have k0 : ∀ j, m.kL r C M₀ s j = if j = 0 then 1 else 0 := fun j => if_neg fun q => hM₀ q.2.1
        have d0 : ∀ μ, dS γ T M₀ μ s = dl γ (cd (ex μ s)) := fun μ => if_pos ⟨lT, hM₀⟩
        refine ⟨1, one_pos, fun μ ν _ a b' => ?_⟩
        dsimp only
        have q : Ps r T M s (ex μ s) (ex ν s) (en a s) (en b' s) = gee (en a s b) (cd (ex μ s)) (en b' s b) (cd (ex ν s)) := by
          rw [Ps_cf hs, decide_eq_false hM, sum_congr rfl fun i _ => by rw [cc, cf_o1 b _ _ _ _ i (out a _ hb') (out b' _ hb')], sum_o, geN_gee]
        rw [q]
        simp only [w]
        simp only [k0, d0, P1, pg, hM₀, if_false]
        rw [sum0]
        have o := gee_dl g0 (en a s b) (en b' s b) (cd (ex μ s)) (cd (ex ν s))
        refine o.symm.trans ?_
        push_cast; ring

noncomputable def Dm (γ : ℂ) (T : Finset Tri) (M₀ : Finset Site) (μ : All T) : ℂ := ∏ s : ↥(sites T), dS γ T M₀ μ s

open Classical in
/-- **the kernel of `ZT` is a positive sum of `form`s** -/
theorem K_form {γ : ℂ} {r : ℝ} (hγ : γ * γ = (((if rev = true then -1 else 1) * (1 / √2) : ℝ) : ℂ)) (hr : 0 < r) (hc : γ * conj γ * (√2 : ℂ) = 1) (h6 : γ * conj γ * (67 / 64) * (2 * (r : ℂ)) = 1)
    {C C' : List Win.Step} {M M₀ : Finset Site} (cu : m.Cu C C' M M₀) : ∃ κ : ℝ, 0 < κ ∧ ∀ μ ν : All T, (∀ s ∈ legs T, s ∈ M₀ → ex μ s = none ∧ ex ν s = none) →
      ((∑ q : Ends T → Bool, ∑ σ : Ends T → Fin 2, if Tied M q σ then wT r T M q * (VM T M (ex μ) (qT T (eL true q)) (eL 0 σ) : ℝ) * (VM T M (ex ν) (qT T (eL true q)) (eL 0 σ) : ℝ) else 0 : ℝ) : ℂ) =
        κ * ∑ t : ↥(sites T) → Fin 3, ((∏ s : ↥(sites T), m.kL r C M₀ s (t s) : ℝ) : ℂ) * (Dm γ T M₀ μ * conj (Dm γ T M₀ ν)) * (form X C C' (m.xl C M₀ μ t) (m.xl C M₀ ν t) : ℂ) := by
  choose κ k0 hκ using m.site_eq hr hc h6 cu
  refine ⟨∏ s, κ s, prod_pos fun s _ => k0 s, fun μ ν no => ?_⟩
  have w : ∀ a b (t : ↥(sites T) → Fin 3) (s : ↥(sites T)), (∏ β, if h : nb s.1 β ∈ T then W C C' (m.xl C M₀ μ t) (m.xl C M₀ ν t) (m.pl a) (m.pl b) (m.e s β h) else 1 : ℝ) =
      ∏ β, if h : nb s.1 β ∈ T then (if Leg X C (m.e s β h) then gee (en a s β) (if s.1 ∈ M₀ then t s else cd (ex μ s)) (en b s β) (if s.1 ∈ M₀ then t s else cd (ex ν s))
          else if KagomeFront.side X (m.e s β h) ∈ C' then om (en a s β) (en b s β) else 1) else 1 := fun a b t s => prod_congr rfl fun β _ => by
    by_cases h : nb s.1 β ∈ T
    · rw [dif_pos h, dif_pos h]; unfold W
      rw [m.pl_e, m.pl_e]
      by_cases l : Leg X C (m.e s β h)
      · rw [dif_pos l, if_pos l]
        have x : ∀ μ : All T, m.xl C M₀ μ t ⟨m.e s β h, l⟩ = if s.1 ∈ M₀ then t s else cd (ex μ s) := fun μ => by
          have g := m.G_e s β h
          unfold xl; dsimp only
          refine (if_congr (by rw [g]) ?_ (by rw [g]))
          exact congrArg t (Subtype.ext g)
        rw [x, x]
      · rw [dif_neg l, if_neg l]
    · rw [dif_neg h, dif_neg h]
  rw [KZ_eq, Complex.ofReal_sum]
  simp_rw [m.form_sites hγ C C', w, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_sum, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have L := (Complex.ofReal_prod univ fun s : ↥(sites T) => Ps r T M s (ex μ s) (ex ν s) (en a s) (en b s)).trans ((prod_congr rfl fun s _ => hκ s μ ν (fun l q => no s.1 l q) a b).trans (prod_mul_distrib.trans (congrArg _ (prod_sum' _))))
  rw [Complex.ofReal_mul, L, mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prodR]
  unfold Dm; push_cast; ring
end Mt
#print axioms Mt.site_eq
#print axioms Mt.K_form
end KagomeGap.Kagome
