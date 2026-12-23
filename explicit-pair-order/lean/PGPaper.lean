import PGCount

/-!
# The two models in textbook form, d = 3, in the normalisation of the papers

`modelA_*`: paper explicit-pair-order, model A, inequality (A.4) and (5.3).  `dwave_*`: paper explicit-dwave-order, Proposition 3.4.

Everything between the word DEFINITIONS and the word AGREEMENT uses Mathlib only; the modes are those of the other files (`ModeA`, `ModeC`: sites with spin, and places of the localised electron).
-/

open Matrix Finset MeasureTheory

noncomputable section

namespace Paper

/-! ## DEFINITIONS -/

section Fermions
variable {M : Type} [Fintype M] [LinearOrder M]
/-- `⟨m| c_a |k⟩`: `±1` if `a` is occupied in `k` and `m` is `k` without `a`; the sign counts the occupied modes before `a`. -/
def ann (a : M) : Matrix (Finset M) (Finset M) ℝ := fun m k => if a ∈ k ∧ m = k.erase a then (-1) ^ (k.filter (· < a)).card else 0
/-- `c*_a`, the adjoint matrix. -/
def cre (a : M) : Matrix (Finset M) (Finset M) ℝ := (ann a)ᵀ
end Fermions

/-- Blocks: `(ℤ/L)³`, `L = 2 n`. -/
abbrev Lat (n : ℕ) : Type := Fin 3 → ZMod (2 * n)

section Lattice
variable {n : ℕ}
/-- `B + e_μ`. -/
def step (B : Lat n) (μ : Fin 3) : Lat n := fun ν => if ν = μ then B ν + 1 else B ν
/-- `B - e_μ`. -/
def back (B : Lat n) (μ : Fin 3) : Lat n := fun ν => if ν = μ then B ν - 1 else B ν
def par (x : ZMod (2 * n)) : ℝ := (-1) ^ x.val
/-- The closing factor `(-1)^(L/2-1)` if `B_μ = L - 1`. -/
def cls (x : ZMod (2 * n)) : ℝ := if x.val = 2 * n - 1 then (-1) ^ (n - 1) else 1
/-- `s_(B,μ) = (-1)^(B_1+...+B_(μ-1))` times the closing factor. -/
def sgn (B : Lat n) (μ : Fin 3) : ℝ := (if μ = 0 then 1 else if μ = 1 then par (B 0) else par (B 0) * par (B 1)) * cls (B μ)
/-- The signed adjacency matrix of the torus of blocks: `s_b` for every bond `b` between `B` and `C`. -/
def nb (B C : Lat n) : ℝ := ∑ μ : Fin 3, ((if C = step B μ then sgn B μ else 0) + (if B = step C μ then sgn C μ else 0))
/-- `ε_B = (-1)^(B_1+B_2+B_3)`. -/
def eps (B : Lat n) : ℝ := (-1) ^ ((B 0).val + (B 1).val + (B 2).val)
end Lattice

section Models
variable {n : ℕ} [NeZero n] {R : Type} [Ring R] [Algebra ℝ R]

/-- Pentagon: `+1` for `x - y = ±1`, `-1` for `x - y = ±2`. -/
def pen (x y : Fin 5) : ℝ := if x - y = 1 ∨ x - y = 4 then 1 else if x - y = 2 ∨ x - y = 3 then -1 else 0

/-- **Model A by its matrix of hopping amplitudes**: `∑ T_{ij} c*_{is} c_{js} - U ∑_i (n_{i↑} n_{i↓} - N_i/2)` over all ordered pairs of sites `i = (B,x)`, `j = (C,y)`,
`T_{ij} = - t σ_xy [B = C] - λ s_b [b joins B and C]`. -/
def HamA (t lam U : ℝ) (c c' : Lat n → Fin 5 → Bool → R) : R :=
  ∑ B, ∑ x, ∑ C, ∑ y, (-(t * (if B = C then pen x y else 0)) - lam * nb B C) • ∑ s : Bool, c' B x s * c C y s
  - U • ∑ B, ∑ x, (c' B x true * c B x true * (c' B x false * c B x false) - (1 / 2 : ℝ) • (c' B x true * c B x true + c' B x false * c B x false))

/-- Neighbours in the ring of four. -/
def ring4 (i j : Fin 4) : ℝ := if j = i + 1 ∨ i = j + 1 then 1 else 0
/-- Amplitude between site `i` of a plaquette and site `j` of a plaquette of a neighbouring block, in units of `-s_b λ/2`. -/
def cont (i j : Fin 4) : ℝ := if i = j then 1 else if j = i + 2 then -1 else 0

/-- One plaquette: `c i s` mobile electrons, `f true`, `f false` the localised one on `p`, `p'`. -/
def plaq (U V tp : ℝ) (c c' : Fin 4 → Bool → R) (f f' : Bool → R) : R :=
  - ∑ i, ∑ j, ring4 i j • ∑ s, c' i s * c j s + U • ∑ i, c' i true * c i true * (c' i false * c i false)
  + V • (f' true * f true * (∑ i, ∑ s, c' i s * c i s - 4)) - ((U + V) / 2) • ∑ i, ∑ s, c' i s * c i s
  - tp • (f' true * f false + f' false * f true)

/-- **The d-wave model by its matrix of hopping amplitudes between sites.** -/
def HamC (U V tp lam : ℝ) (c c' : Lat n → Fin 4 → Fin 4 → Bool → R) (f f' : Lat n → Fin 4 → Bool → R) : R :=
  ∑ B, ∑ x, plaq U V tp (c B x) (c' B x) (f B x) (f' B x)
  + ∑ B, ∑ x, ∑ i, ∑ C, ∑ y, ∑ j, (-(lam / 2) * nb B C * cont i j) • ∑ s, c' B x i s * c C y j s
end Models

section Words
variable {m I : Type} [Fintype m] [DecidableEq m] [Fintype I]
/-- Imaginary-time Heisenberg operator `e^{tH} O e^{-tH}`. -/
def heis (H : Matrix m m ℝ) (t : ℝ) (O : Matrix m m ℝ) : Matrix m m ℝ := NormedSpace.exp (t • H) * O * NormedSpace.exp ((-t) • H)

open Classical in
/-- `T[O_0(t_0) O_1(t_1) O_2(t_2) O_3(t_3)]`: later times to the left, with the sign of the permutation. -/
def Tord (H : Matrix m m ℝ) (t : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) : Matrix m m ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), if StrictAnti (t ∘ σ) then
    ((Equiv.Perm.sign σ : ℤ) : ℝ) • (heis H (t (σ 0)) (O (σ 0)) * heis H (t (σ 1)) (O (σ 1)) * heis H (t (σ 2)) (O (σ 2)) * heis H (t (σ 3)) (O (σ 3))) else 0

/-- `⟨T X_B X_C⟩` for `X_B = (1/2) ε_B ∑_{ij} ∬ κ w((t,i),(t',j)) T[ψ_B(i,t) ψ_B(j,t')] dt dt'`, times in `(0,β]`. -/
def XX {n : ℕ} (av : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (κ β : ℝ) (ψ : Lat n → I → Matrix m m ℝ) (w : I → I → ℝ → ℝ → ℝ) (B C : Lat n) : ℝ :=
  eps B * eps C * (1 / 4) * ∑ i : Fin 4 → I, ∫ t in {t : Fin 4 → ℝ | ∀ a, 0 < t a ∧ t a ≤ β},
    (κ * w (i 0) (i 1) (t 0) (t 1)) * (κ * w (i 2) (i 3) (t 2) (t 3)) * av (Tord H t ![ψ B (i 0), ψ B (i 1), ψ C (i 2), ψ C (i 3)])

/-- `⟨T (∑_b h(b) (X_B - X_{B+μ}))²⟩`. -/
def KK {n : ℕ} [NeZero n] (av : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (κ β : ℝ) (ψ : Lat n → I → Matrix m m ℝ) (w : I → I → ℝ → ℝ → ℝ) (h : Lat n → Fin 3 → ℝ) : ℝ :=
  ∑ B, ∑ μ, ∑ C, ∑ ν, h B μ * h C ν * (XX av H κ β ψ w B C - XX av H κ β ψ w B (step C ν) - XX av H κ β ψ w (step B μ) C + XX av H κ β ψ w (step B μ) (step C ν))

/-- `∑_{ij} ∬ w((t,i),(t',j))² dt dt'` over the square `(0,β]²`. -/
def sq (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) : ℝ := ∑ i, ∑ j, ∫ t in {t : Fin 2 → ℝ | ∀ a, 0 < t a ∧ t a ≤ β}, w i j (t 0) (t 1) ^ 2

/-- Real, bounded, antisymmetric, continuous in the times at almost every point of the square. -/
def Allowed (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) : Prop := (∀ i j t t', w i j t t' = - w j i t' t) ∧ (∃ c : ℝ, ∀ i j t t', |w i j t t'| ≤ c) ∧
  ∀ i j, ∀ᵐ p : ℝ × ℝ, p ∈ Set.Ioc 0 β ×ˢ Set.Ioc 0 β → ContinuousAt (fun p : ℝ × ℝ => w i j p.1 p.2) p
end Words

/-- Letters, from the annihilators `a` of the contact orbitals and their adjoints `a'`: `a*, a` on even blocks, `a, -a*` on odd blocks. -/
def letter {n : ℕ} {R S : Type} [Neg R] (a a' : Lat n → S → R) (B : Lat n) (i : S ×ₗ Bool) : R :=
  if ((B 0).val + (B 1).val + (B 2).val) % 2 = 0 then (if (ofLex i).2 then a' B (ofLex i).1 else a B (ofLex i).1) else (if (ofLex i).2 then a B (ofLex i).1 else - a' B (ofLex i).1)

section Concrete
variable (n : ℕ) [NeZero n]
abbrev MA : Type := GD.Blk (fun _ : Fin 3 => n) ×ₗ PG.ModeA
abbrev MC : Type := GD.Blk (fun _ : Fin 3 => n) ×ₗ PG.ModeC
/-- `H_A` on the Fock space of all electrons. -/
def HA (t lam U : ℝ) : Matrix (Finset (MA n)) (Finset (MA n)) ℝ :=
  HamA (n := n) t lam U (fun B x s => ann (toLex (B, PG.mA x s))) (fun B x s => cre (toLex (B, PG.mA x s)))
/-- The d-wave Hamiltonian on the Fock space of all mobile and localised electrons. -/
def HC (U V tp lam : ℝ) : Matrix (Finset (MC n)) (Finset (MC n)) ℝ :=
  HamC (n := n) U V tp lam (fun B x i s => ann (toLex (B, PG.mC x i s))) (fun B x i s => cre (toLex (B, PG.mC x i s)))
    (fun B x p => ann (toLex (B, if p then PG.pC x else PG.pC' x))) (fun B x p => cre (toLex (B, if p then PG.pC x else PG.pC' x)))
/-- `â_{Bs} = 5^{-1/2} ∑_x c_{Bxs}`. -/
def aA (op : MA n → Matrix (Finset (MA n)) (Finset (MA n)) ℝ) (B : Lat n) (s : Bool) : Matrix (Finset (MA n)) (Finset (MA n)) ℝ :=
  (Real.sqrt 5)⁻¹ • ∑ x : Fin 5, op (toLex (B, PG.mA x s))
/-- `∑_x A_{Bxσ}` (`(true, σ)`) and `∑_x E_{Bxσ}` (`(false, σ)`). -/
def aC (op : MC n → Matrix (Finset (MC n)) (Finset (MC n)) ℝ) (B : Lat n) (o : PG.OrbC) : Matrix (Finset (MC n)) (Finset (MC n)) ℝ :=
  ∑ x : Fin 4, (Real.sqrt 2)⁻¹ • (if o.1 then op (toLex (B, PG.mC x 0 o.2)) - op (toLex (B, PG.mC x 2 o.2)) else op (toLex (B, PG.mC x 1 o.2)) - op (toLex (B, PG.mC x 3 o.2)))
variable {n}
/-- Exactly one localised electron on every plaquette. -/
def oneLoc (ξ : Finset (MC n)) : Prop := ∀ (B : Lat n) (x : Fin 4),
  ((toLex (B, PG.pC x) : MC n) ∈ ξ ∧ (toLex (B, PG.pC' x) : MC n) ∉ ξ) ∨ ((toLex (B, PG.pC x) : MC n) ∉ ξ ∧ (toLex (B, PG.pC' x) : MC n) ∈ ξ)
/-- The number of mobile electrons. -/
def mob (ξ : Finset (MC n)) : ℕ := (univ.filter fun q : Lat n × Fin 4 × Fin 4 × Bool => (toLex (q.1, PG.mC q.2.1 q.2.2.1 q.2.2.2) : MC n) ∈ ξ).card
end Concrete

open Classical in
/-- The projection onto the basis states with the property `p`. -/
def proj {M : Type} [DecidableEq M] (p : Finset M → Prop) : Matrix (Finset M) (Finset M) ℝ := diagonal fun ξ => if p ξ then 1 else 0

/-! ## AGREEMENT -/

section Fermions
variable {M : Type} [Fintype M] [LinearOrder M]
theorem T_ann (a : M) : (GD.cM a : Matrix (Finset M) (Finset M) ℝ) = ann a := by
  ext ξ η
  have h0 : (GD.cM a : Matrix (Finset M) (Finset M) ℝ) ξ η = GD.an a (Pi.single η 1) ξ := LinearMap.toMatrixAlgEquiv'_apply _ _ _
  rw [h0, GD.an_apply]
  unfold ann
  by_cases h : a ∈ ξ
  · rw [ite_eq_left h, ite_eq_right]
    rintro ⟨_, h2⟩; rw [h2] at h; simp at h
  · rw [ite_eq_right h]
    by_cases h' : insert a ξ = η
    · have h1 : a ∈ η := h' ▸ mem_insert_self _ _
      have h2 : ξ = η.erase a := by rw [← h', erase_insert h]
      rw [ite_eq_left ⟨h1, h2⟩, h', Pi.single_eq_same, mul_one]
      unfold GD.sg GD.below
      congr 2
      rw [← h', filter_insert, ite_eq_right (lt_irrefl a)]
    · rw [Pi.single_eq_of_ne h', mul_zero, ite_eq_right]
      rintro ⟨h1, h2⟩; exact h' (by rw [h2, insert_erase h1])
theorem T_cre (a : M) : (GD.dM a : Matrix (Finset M) (Finset M) ℝ) = cre a := by unfold cre; rw [← T_ann, PG.cM_transpose]
/-- The canonical relations hold for the textbook matrices. -/
theorem car (a b : M) : ann a * ann b + ann b * ann a = 0 ∧ cre a * cre b + cre b * cre a = 0 ∧ ann a * cre b + cre b * ann a = if a = b then 1 else 0 := by
  simp only [← T_ann, ← T_cre]; exact ⟨GD.CAR_M.cc a b, GD.CAR_M.dd a b, GD.CAR_M.cd a b⟩
/-- `c*_a c_a` counts the electrons in the mode `a`. -/
theorem occupied (a : M) : cre a * ann a = proj fun ξ => a ∈ ξ := by
  rw [← T_ann, ← T_cre, PG.dM_cM]; unfold proj; refine congrArg diagonal (funext fun ξ => ?_)
  by_cases h : a ∈ ξ
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
end Fermions

section Lattice
variable {n : ℕ} [NeZero n]
theorem par_succ (x : ZMod (2 * n)) : par (x + 1) = - par x := by
  have h := GD.σ_add x 1; rw [GD.σ_one] at h; unfold GD.σ at h; unfold par; rw [h]; ring
theorem neg_one_iff (x : ZMod (2 * n)) : x = -1 ↔ x.val = 2 * n - 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e : ((2 * n - 1 : ℕ) : ZMod (2 * n)) = -1 := by rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have e2 : (-1 : ZMod (2 * n)).val = 2 * n - 1 := by rw [← e, ZMod.val_natCast_of_lt (by omega)]
  exact ⟨fun h => by rw [h]; exact e2, fun h => ZMod.val_injective _ (h.trans e2.symm)⟩
theorem T_cls (x : ZMod (2 * n)) : GD.cl x = cls x := by
  unfold GD.cl cls; by_cases h : x = -1
  · rw [ite_eq_left h, ite_eq_left ((neg_one_iff x).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((neg_one_iff x).2 h')]
theorem T_sgn (B : Lat n) (μ : Fin 3) : GD.sT (⟨B, μ⟩ : GD.Bnd (fun _ : Fin 3 => n)) = sgn B μ := by
  show GD.prT (n := fun _ : Fin 3 => n) (univ.filter (· < μ)) B * GD.cl (B μ) = _
  rw [T_cls]; unfold sgn; congr 1
  have e0 : (univ.filter (· < (0 : Fin 3))) = ∅ := by decide
  have e1 : (univ.filter (· < (1 : Fin 3))) = {0} := by decide
  have e2 : (univ.filter (· < (2 : Fin 3))) = {0, 1} := by decide
  unfold GD.prT
  fin_cases μ
  · show ∏ κ ∈ univ.filter (· < (0 : Fin 3)), GD.σ (B κ) = _
    rw [e0]; simp
  · show ∏ κ ∈ univ.filter (· < (1 : Fin 3)), GD.σ (B κ) = _
    rw [e1, prod_singleton]; rfl
  · show ∏ κ ∈ univ.filter (· < (2 : Fin 3)), GD.σ (B κ) = _
    rw [e2, prod_pair (by decide)]; rfl
omit [NeZero n] in
theorem T_step (B : Lat n) (μ : Fin 3) : GD.shift (n := fun _ : Fin 3 => n) B μ = step B μ := by
  funext ν; unfold GD.shift GD.upd step
  by_cases h : ν = μ
  · subst h; rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne h, ite_eq_right h]
omit [NeZero n] in
theorem even_iff (B : Lat n) : GD.evT (n := fun _ : Fin 3 => n) B = true ↔ ((B 0).val + (B 1).val + (B 2).val) % 2 = 0 := by
  unfold GD.evT; rw [decide_eq_true_eq, Fin.sum_univ_three, Nat.even_iff]
omit [NeZero n] in
theorem T_eps (B : Lat n) : PG.epsB (n := fun _ : Fin 3 => n) B = eps B := by
  unfold PG.epsB eps
  by_cases h : ((B 0).val + (B 1).val + (B 2).val) % 2 = 0
  · rw [ite_eq_left ((even_iff B).2 h), (Nat.even_iff.2 h).neg_one_pow]
  · rw [ite_eq_right fun h' => h ((even_iff B).1 h'), (Nat.odd_iff.2 (by omega)).neg_one_pow]

/-- **Flux `π`** through every unit square of the torus of blocks, closing squares included. -/
theorem flux (B : Lat n) {μ ν : Fin 3} (h : μ < ν) : sgn B μ * sgn (step B μ) ν * sgn (step B ν) μ * sgn B ν = -1 := by
  have hp : ∀ x : ZMod (2 * n), par x * par x = 1 := fun x => by unfold par; rw [← mul_pow]; norm_num
  have hc : ∀ x : ZMod (2 * n), cls x * cls x = 1 := fun x => by unfold cls; split_ifs <;> [(rw [← mul_pow]; norm_num); norm_num]
  have h3 : (μ = 0 ∧ ν = 1) ∨ (μ = 0 ∧ ν = 2) ∨ (μ = 1 ∧ ν = 2) := by revert μ ν; decide
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : sgn B 0 * sgn (step B 0) 1 * sgn (step B 1) 0 * sgn B 1 = - (cls (B 0) * cls (B 0)) * (cls (B 1) * cls (B 1)) * (par (B 0) * par (B 0)) := by
      simp [sgn, step, par_succ]; ring
    rw [e, hc, hc, hp]; norm_num
  · have e : sgn B 0 * sgn (step B 0) 2 * sgn (step B 2) 0 * sgn B 2 = - (cls (B 0) * cls (B 0)) * (cls (B 2) * cls (B 2)) * (par (B 0) * par (B 0)) * (par (B 1) * par (B 1)) := by
      simp [sgn, step, par_succ]; ring
    rw [e, hc, hc, hp, hp]; norm_num
  · have e : sgn B 1 * sgn (step B 1) 2 * sgn (step B 2) 1 * sgn B 2 = - (cls (B 1) * cls (B 1)) * (cls (B 2) * cls (B 2)) * (par (B 0) * par (B 0)) * (par (B 0) * par (B 0)) * (par (B 1) * par (B 1)) := by
      simp [sgn, step, par_succ]; ring
    rw [e, hc, hc, hp, hp]; norm_num

theorem bnd_sum {V : Type} [AddCommMonoid V] (f : GD.Bnd (fun _ : Fin 3 => n) → V) : ∑ b, f b = ∑ B : Lat n, ∑ μ : Fin 3, f ⟨B, μ⟩ := by
  let e : GD.Bnd (fun _ : Fin 3 => n) ≃ Lat n × Fin 3 := ⟨fun b => (b.1, b.2), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.sum_prod_type (f := fun p : Lat n × Fin 3 => f ⟨p.1, p.2⟩)]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem nb_sum {V : Type} [AddCommGroup V] [Module ℝ V] (F : Lat n → Lat n → V) :
    ∑ B, ∑ C, nb B C • F B C = ∑ B, ∑ μ : Fin 3, sgn B μ • (F B (step B μ) + F (step B μ) B) := by
  have e : ∀ B C, nb B C • F B C = ∑ μ : Fin 3, (if C = step B μ then sgn B μ • F B C else 0) + ∑ μ : Fin 3, (if B = step C μ then sgn C μ • F B C else 0) := by
    intro B C; unfold nb; rw [sum_add_distrib, add_smul, sum_smul, sum_smul]; simp only [ite_smul, zero_smul]
  simp only [e, sum_add_distrib, smul_add]
  congr 1
  · refine sum_congr rfl fun B _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun μ _ => ?_
    rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  · rw [sum_comm]
    refine sum_congr rfl fun C _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun μ _ => ?_
    rw [sum_ite_eq', ite_eq_left (mem_univ _)]
end Lattice

section FormA
variable {n : ℕ} [NeZero n] {R : Type} [Ring R] [Algebra ℝ R]

theorem T_pen (x y : Fin 5) : PG.pent x y = pen x y := by
  have h : ∀ x y : Fin 5, PG.pentZ x y = if x - y = 1 ∨ x - y = 4 then 1 else if x - y = 2 ∨ x - y = 3 then -1 else 0 := by decide
  unfold PG.pent pen; rw [h]; split_ifs <;> simp

theorem ord_sum {V : Type} [AddCommGroup V] [Module ℝ V] (a : Fin 5 → Fin 5 → ℝ) (hs : ∀ x y, a x y = a y x) (hd : ∀ x, a x x = 0) (F : Fin 5 → Fin 5 → V) :
    ∑ x, ∑ y, (if x < y then a x y else 0) • (F x y + F y x) = ∑ x, ∑ y, a x y • F x y := by
  have h : ∀ x y, a x y • F x y = (if x < y then a x y else 0) • F x y + (if y < x then a y x else 0) • F x y := fun x y => by
    rcases lt_trichotomy x y with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [hd]
    · simp [h, h.not_gt, hs x y]
  simp only [h, smul_add, sum_add_distrib]
  congr 1
  exact sum_comm

theorem HamA_form (t lam U : ℝ) (c c' : Lat n → Fin 5 → Bool → R) :
    - t • ∑ B, ∑ x, ∑ y, (if x < y then pen x y else 0) • ∑ s : Bool, (c' B x s * c B y s + c' B y s * c B x s)
    - lam • ∑ B, ∑ μ : Fin 3, sgn B μ • ∑ x, ∑ y, ∑ s : Bool, (c' B x s * c (step B μ) y s + c' (step B μ) y s * c B x s)
    - U • ∑ B, ∑ x, (c' B x true * c B x true * (c' B x false * c B x false) - (1 / 2 : ℝ) • (c' B x true * c B x true + c' B x false * c B x false))
    = HamA t lam U c c' := by
  unfold HamA
  congr 1
  let G : Lat n → Fin 5 → Lat n → Fin 5 → R := fun B x C y => ∑ s : Bool, c' B x s * c C y s
  let F : Lat n → Lat n → R := fun B C => ∑ x, ∑ y, G B x C y
  have h1 : ∀ B, ∑ x, ∑ y, (if x < y then pen x y else 0) • ∑ s : Bool, (c' B x s * c B y s + c' B y s * c B x s) = ∑ x, ∑ y, pen x y • G B x B y := fun B => by
    rw [← ord_sum pen (fun x y => by rw [← T_pen, ← T_pen]; exact PG.pent_symm x y) (fun x => by rw [← T_pen]; exact PG.pent_self x) fun x y => G B x B y]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [sum_add_distrib]
  have h2 : ∀ B C, ∑ x, ∑ y, ∑ s : Bool, (c' B x s * c C y s + c' C y s * c B x s) = F B C + F C B := fun B C => by
    simp only [sum_add_distrib]; congr 1; exact sum_comm
  have h3 : ∀ B x, ∑ C, ∑ y, (if B = C then pen x y else 0) • G B x C y = ∑ y, pen x y • G B x B y := fun B x => by
    rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
    simp only [ite_smul, zero_smul]; rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  have h4 : ∀ B, ∑ x, ∑ C, nb B C • ∑ y, G B x C y = ∑ C, nb B C • F B C := fun B => by
    rw [sum_comm]; refine sum_congr rfl fun C _ => ?_; simp only [F, smul_sum]
  simp only [h1, h2]
  rw [← nb_sum F]
  show _ = ∑ B, ∑ x, ∑ C, ∑ y, (-(t * (if B = C then pen x y else 0)) - lam * nb B C) • G B x C y
  simp only [sub_smul, neg_smul, mul_smul, sum_sub_distrib, sum_neg_distrib, ← smul_sum, h3, h4]

/-- **`PG.HA` is the textbook Hamiltonian of model A.** -/
theorem T_HA (t lam U : ℝ) : PG.HA (fun _ : Fin 3 => n) t lam U = HA n t lam U := by
  unfold HA; rw [← HamA_form]; unfold PG.HA
  simp only [bnd_sum, T_sgn, T_step, T_pen]
  simp only [← T_ann, ← T_cre]
  rfl
end FormA

section FormC
variable {n : ℕ} [NeZero n] {R : Type} [Ring R] [Algebra ℝ R]

theorem T_plaq (U V tp : ℝ) (g g' : PG.ModeC → R) (x : Fin 4) :
    PG.hC g g' U V tp x = plaq U V tp (fun i s => g (PG.mC x i s)) (fun i s => g' (PG.mC x i s)) (fun p => g (if p then PG.pC x else PG.pC' x)) (fun p => g' (if p then PG.pC x else PG.pC' x)) := by
  have e1 : ∀ G : Fin 4 → Fin 4 → R, ∑ i, ∑ j, ring4 i j • G i j = ∑ i, (G i (i + 1) + G (i + 1) i) := fun G => by
    simp [Fin.sum_univ_four, ring4]; abel
  have e2 : (4 : ℝ) • (1 : R) = 4 := by rw [← Algebra.algebraMap_eq_smul_one]; exact map_ofNat _ 4
  unfold PG.hC plaq PG.NC
  rw [e1, e2]
  simp only [sum_add_distrib]
  rfl

theorem T_contact (g g' : PG.ModeC → R) (x y : Fin 4) (s : Bool) :
    PG.AC g' x s * PG.AC g y s + PG.EC g' x s * PG.EC g y s = (1 / 2 : ℝ) • ∑ i, ∑ j, cont i j • (g' (PG.mC x i s) * g (PG.mC y j s)) := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold PG.AC PG.EC
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h2, ← smul_add]
  congr 1
  simp [Fin.sum_univ_four, cont, sub_mul, mul_sub]
  abel

theorem HamC_form (U V tp lam : ℝ) (g g' : Lat n → PG.ModeC → R) :
    ∑ B, ∑ x : Fin 4, PG.hC (g B) (g' B) U V tp x - lam • ∑ B, ∑ μ : Fin 3, sgn B μ • ∑ x : Fin 4, ∑ y : Fin 4, ∑ s : Bool,
      (PG.AC (g' B) x s * PG.AC (g (step B μ)) y s + PG.EC (g' B) x s * PG.EC (g (step B μ)) y s
        + (PG.AC (g' (step B μ)) y s * PG.AC (g B) x s + PG.EC (g' (step B μ)) y s * PG.EC (g B) x s))
    = HamC U V tp lam (fun B x i s => g B (PG.mC x i s)) (fun B x i s => g' B (PG.mC x i s)) (fun B x p => g B (if p then PG.pC x else PG.pC' x))
        (fun B x p => g' B (if p then PG.pC x else PG.pC' x)) := by
  unfold HamC
  simp only [T_plaq]
  rw [sub_eq_add_neg]; congr 1
  let F : Lat n → Lat n → R := fun B C => ∑ x : Fin 4, ∑ y : Fin 4, ∑ s : Bool, (PG.AC (g' B) x s * PG.AC (g C) y s + PG.EC (g' B) x s * PG.EC (g C) y s)
  have h2 : ∀ B C, ∑ x : Fin 4, ∑ y : Fin 4, ∑ s : Bool, (PG.AC (g' B) x s * PG.AC (g C) y s + PG.EC (g' B) x s * PG.EC (g C) y s
      + (PG.AC (g' C) y s * PG.AC (g B) x s + PG.EC (g' C) y s * PG.EC (g B) x s)) = F B C + F C B := fun B C => by
    have h : ∀ P Q : Fin 4 → Fin 4 → Bool → R, ∑ x, ∑ y, ∑ s, (P x y s + Q x y s) = ∑ x, ∑ y, ∑ s, P x y s + ∑ y, ∑ x, ∑ s, Q x y s := fun P Q => by
      simp only [sum_add_distrib]; congr 1; exact sum_comm
    exact h _ _
  simp only [h2]
  rw [← nb_sum F, smul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun B _ => ?_
  have h5 : ∀ C, F B C = (1 / 2 : ℝ) • ∑ x : Fin 4, ∑ i : Fin 4, ∑ y : Fin 4, ∑ j : Fin 4, cont i j • ∑ s : Bool, g' B (PG.mC x i s) * g C (PG.mC y j s) := fun C => by
    simp only [F, T_contact, ← smul_sum]; congr 1
    refine sum_congr rfl fun x _ => ?_
    refine (sum_congr rfl fun y _ => ?_).trans sum_comm
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [smul_sum]
  simp only [h5]
  rw [smul_sum, ← sum_neg_distrib]
  have h6 : ∀ G : Fin 4 → Fin 4 → Lat n → R, ∑ x, ∑ i, ∑ C, G x i C = ∑ C, ∑ x, ∑ i, G x i C := fun G => by
    exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
  rw [h6]
  refine sum_congr rfl fun C _ => ?_
  simp only [smul_sum, ← sum_neg_distrib, smul_smul, ← neg_smul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
  congr 1; ring

/-- **`PG.HC` is the textbook Hamiltonian of the d-wave model.** -/
theorem T_HC (U V tp lam : ℝ) : PG.HC (fun _ : Fin 3 => n) U V tp lam = HC n U V tp lam := by
  have h := HamC_form (n := n) U V tp lam (fun B a => (ann (toLex (B, a)) : Matrix (Finset (MC n)) (Finset (MC n)) ℝ)) (fun B a => cre (toLex (B, a)))
  unfold HC; rw [← h]; unfold PG.HC
  simp only [bnd_sum, T_sgn, T_step]
  simp only [← T_ann, ← T_cre]
  rfl
end FormC

section WordsT
variable {m I : Type} [Fintype m] [DecidableEq m] [Fintype I]

theorem tprod4_heis (H : Matrix m m ℝ) (β : ℝ) (s : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) :
    GD.tprod4 H β s O = NormedSpace.exp (-β • H) * (heis H (s 0) (O 0) * heis H (s 1) (O 1) * heis H (s 2) (O 2) * heis H (s 3) (O 3)) := by
  have e : ∀ x y : ℝ, NormedSpace.exp (-(x - y) • H) = NormedSpace.exp ((-x) • H) * NormedSpace.exp (y • H) := fun x y => by
    rw [← PG.exp_add']; congr 2; ring
  unfold GD.tprod4 heis
  rw [e, e, e, e]; simp only [mul_assoc]

/-- The time-ordered insertion `TO` under `Tr P (·)` is `Tr P e^{-βH} T[...]` with Heisenberg operators. -/
theorem TO_Tord (P H : Matrix m m ℝ) (β z : ℝ) (t : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) :
    GD.TO (fun X => z * trace (P * X)) H β t O = z * trace (P * NormedSpace.exp (-β • H) * Tord H t O) := by
  unfold GD.TO Tord
  rw [mul_sum, trace_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · show ((Equiv.Perm.sign σ : ℤ) : ℝ) * (z * trace (P * GD.tprod4 H β (t ∘ σ) (O ∘ σ))) = _
    rw [tprod4_heis, mul_smul_comm, trace_smul, smul_eq_mul, ← mul_assoc P]
    simp only [Function.comp]; ring
  · rw [mul_zero, trace_zero, mul_zero]

theorem Tord_smul (H : Matrix m m ℝ) (t : Fin 4 → ℝ) (a : ℝ) (x y z u : Matrix m m ℝ) :
    Tord H t ![a • x, a • y, a • z, a • u] = a ^ 4 • Tord H t ![x, y, z, u] := by
  have e : ![a • x, a • y, a • z, a • u] = fun k => a • ![x, y, z, u] k := by funext k; fin_cases k <;> rfl
  have e2 : ∀ (s : ℝ) (O : Matrix m m ℝ), heis H s (a • O) = a • heis H s O := fun s O => by unfold heis; rw [mul_smul_comm, smul_mul_assoc]
  rw [e]; unfold Tord; rw [smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · simp only [e2, smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  · rw [smul_zero]

theorem cube_eq (β : ℝ) (k : ℕ) : GD.cube β k = {t : Fin k → ℝ | ∀ a, 0 < t a ∧ t a ≤ β} := by
  ext t; simp [GD.cube, Set.mem_pi, Set.mem_Ioc]

variable {n : ℕ} [NeZero n]

theorem XX_eq (P H : Matrix m m ℝ) (z κ a r lam β : ℝ) (hr : κ ^ 2 * a ^ 4 = lam ^ 4 * r ^ 2) (ψ : Lat n → I → Matrix m m ℝ) (w : I → I → ℝ → ℝ → ℝ) (B C : Lat n) :
    PG.XXm (PG.epsB (n := fun _ : Fin 3 => n)) (fun _ => lam) ψ (fun X => z * trace (P * X)) H β (fun i j t t' => r * w i j t t') B C
      = XX (fun X => z * trace (P * NormedSpace.exp (-β • H) * X)) H κ β (fun B i => a • ψ B i) w B C := by
  unfold PG.XXm XX
  rw [T_eps, T_eps, cube_eq, mul_assoc (eps B * eps C)]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  congr 1; funext t
  rw [TO_Tord, Tord_smul]; beta_reduce; rw [mul_smul_comm, trace_smul, smul_eq_mul]
  linear_combination (- (w (i 0) (i 1) (t 0) (t 1) * w (i 2) (i 3) (t 2) (t 3) * (z * trace (P * NormedSpace.exp (-β • H) * Tord H t ![ψ B (i 0), ψ B (i 1), ψ C (i 2), ψ C (i 3)])))) * hr

/-- The left side of the theorems, for any scaling `r` of the weight and `a` of the letters. -/
theorem KK_eq (P H : Matrix m m ℝ) (z κ a r lam β : ℝ) (hr : κ ^ 2 * a ^ 4 = lam ^ 4 * r ^ 2) (ψ : Lat n → I → Matrix m m ℝ) (w : I → I → ℝ → ℝ → ℝ) (h : Lat n → Fin 3 → ℝ) :
    PG.TKm (n := fun _ : Fin 3 => n) PG.epsB (fun _ => lam) ψ (fun X => z * trace (P * X)) H β (fun i j t t' => r * w i j t t') (fun b => h b.1 b.2)
      = KK (fun X => z * trace (P * NormedSpace.exp (-β • H) * X)) H κ β (fun B i => a • ψ B i) w h := by
  unfold PG.TKm KK
  simp only [bnd_sum, T_step, XX_eq P H z κ a r lam β hr]

theorem sq_eq (lam r β : ℝ) (w : I → I → ℝ → ℝ → ℝ) : PG.wnm (fun _ : I => lam) β (fun i j t t' => r * w i j t t') = lam ^ 2 * r ^ 2 * sq β w := by
  unfold PG.wnm sq
  rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
  rw [cube_eq]; simp only [mul_pow]; rw [integral_const_mul]; ring

theorem weight_smul {β : ℝ} {w : I → I → ℝ → ℝ → ℝ} (hw : Allowed β w) (r : ℝ) : PG.Weight β (fun i j t t' => r * w i j t t') where
  anti i j t t' := by rw [hw.1 i j t t']; ring
  bdd := by
    obtain ⟨c, hc⟩ := hw.2.1
    exact ⟨|r| * c, fun i j t t' => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc i j t t') (abs_nonneg _)⟩
  cont i j := by filter_upwards [hw.2.2 i j] with p hp hp2; exact continuousAt_const.mul (hp hp2)

/-- **Summation by parts**: `∑_b h(b) (X_B - X_{B+μ}) = ∑_B D(B) X_B`, `D(B) = ∑_μ (h(B,μ) - h(B-e_μ,μ))`. -/
theorem parts (av : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (κ β : ℝ) (ψ : Lat n → I → Matrix m m ℝ) (w : I → I → ℝ → ℝ → ℝ) (h : Lat n → Fin 3 → ℝ) :
    KK av H κ β ψ w h = ∑ B, ∑ C, (∑ μ, (h B μ - h (back B μ) μ)) * (∑ ν, (h C ν - h (back C ν) ν)) * XX av H κ β ψ w B C := by
  have hs : ∀ (μ : Fin 3) (B : Lat n), back (step B μ) μ = B := fun μ B => by funext ν; unfold back step; by_cases h : ν = μ <;> simp [h]
  have hb : ∀ (μ : Fin 3) (B : Lat n), step (back B μ) μ = B := fun μ B => by funext ν; unfold back step; by_cases h : ν = μ <;> simp [h]
  have one : ∀ G : Lat n → ℝ, ∑ B, ∑ μ, h B μ * (G B - G (step B μ)) = ∑ B, (∑ μ, (h B μ - h (back B μ) μ)) * G B := fun G => by
    have h1 : ∀ μ : Fin 3, ∑ B, h B μ * G (step B μ) = ∑ B, h (back B μ) μ * G B := fun μ =>
      Fintype.sum_equiv ⟨fun B => step B μ, fun B => back B μ, hs μ, hb μ⟩ _ _ fun B => by
        show _ = h (back (step B μ) μ) μ * G (step B μ); rw [hs]
    simp only [mul_sub, sum_sub_distrib, sum_mul, sub_mul]
    congr 1
    rw [sum_comm]; simp only [h1]; exact sum_comm
  unfold KK
  have e : ∀ B μ, ∑ C, ∑ ν, h B μ * h C ν * (XX av H κ β ψ w B C - XX av H κ β ψ w B (step C ν) - XX av H κ β ψ w (step B μ) C + XX av H κ β ψ w (step B μ) (step C ν))
      = h B μ * ((fun B => ∑ C, (∑ ν, (h C ν - h (back C ν) ν)) * XX av H κ β ψ w B C) B - (fun B => ∑ C, (∑ ν, (h C ν - h (back C ν) ν)) * XX av H κ β ψ w B C) (step B μ)) := fun B μ => by
    show _ = h B μ * (∑ C, (∑ ν, (h C ν - h (back C ν) ν)) * XX av H κ β ψ w B C - ∑ C, (∑ ν, (h C ν - h (back C ν) ν)) * XX av H κ β ψ w (step B μ) C)
    rw [← one, ← one, ← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun C _ => ?_
    rw [← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun ν _ => ?_
    ring
  simp only [e]
  rw [one]; refine sum_congr rfl fun B _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun C _ => by ring
end WordsT

section Ground
variable {m : Type} [Fintype m] [DecidableEq m]
theorem mat_ext {P Q : Matrix m m ℝ} (h : ∀ v, P *ᵥ v = Q *ᵥ v) : P = Q := by
  ext i j; have := congrFun (h (Pi.single j 1)) i; simpa using this
/-- A symmetric projection is determined by the vectors that it fixes. -/
theorem proj_unique {P Q : Matrix m m ℝ} (p1 : P.IsSymm) (p2 : P * P = P) (q1 : Q.IsSymm) (q2 : Q * Q = Q) (h : ∀ v, P *ᵥ v = v ↔ Q *ᵥ v = v) : P = Q := by
  have a : Q * P = P := mat_ext fun v => by rw [← mulVec_mulVec]; exact (h _).1 (by rw [mulVec_mulVec, p2])
  have b : P * Q = Q := mat_ext fun v => by rw [← mulVec_mulVec]; exact (h _).2 (by rw [mulVec_mulVec, q2])
  have c := congrArg transpose a
  rw [transpose_mul, p1.eq, q1.eq, b] at c; exact c.symm

theorem mul_exp_of_mul_zero {P A : Matrix m m ℝ} (h : P * A = 0) : P * NormedSpace.exp A = P := by
  letI : NormedRing (Matrix m m ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_left P
  have h2 : ∀ k : ℕ, k ≠ 0 → P * ((k.factorial : ℝ)⁻¹ • A ^ k) = 0 := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]
  have h3 := h1.unique (hasSum_single 0 h2)
  exact h3.trans (by simp)

theorem heis_shift (H : Matrix m m ℝ) (E t : ℝ) (O : Matrix m m ℝ) : heis (H - E • 1) t O = heis H t O := by
  unfold heis
  have a := PG.exp_shift (-t) E H; have b := PG.exp_shift t E H
  rw [neg_neg] at a
  rw [a, b, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add]
  rw [show -t * E + t * E = 0 by ring, Real.exp_zero, one_smul]

theorem Tord_shift (H : Matrix m m ℝ) (E : ℝ) (t : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) : Tord (H - E • 1) t O = Tord H t O := by
  unfold Tord; simp only [heis_shift]

/-- In a ground state average the length `τ` of the time interval drops out of the exponentials: `P0 e^{-τ(H-E0)} = P0`. -/
theorem P0_exp {P H : Matrix m m ℝ} {E τ : ℝ} (hP : P.IsSymm) (hP2 : P * P = P) (hH : H.IsSymm) (h : ∀ v, P *ᵥ v = v → H *ᵥ v = E • v) :
    P * NormedSpace.exp (-τ • (H - E • 1)) = P := by
  have a : H * P = E • P := mat_ext fun v => by
    rw [← mulVec_mulVec, h _ (by rw [mulVec_mulVec, hP2]), smul_mulVec]
  have b : P * H = E • P := by have := congrArg transpose a; rwa [transpose_mul, transpose_smul, hP.eq, hH.eq] at this
  refine mul_exp_of_mul_zero ?_
  rw [mul_smul_comm, mul_sub, b, mul_smul_comm, mul_one, sub_self, smul_zero]

theorem XX_shift {I : Type} [Fintype I] {n : ℕ} (av : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (E κ β : ℝ) (ψ : Lat n → I → Matrix m m ℝ) (w : I → I → ℝ → ℝ → ℝ) (B C : Lat n) :
    XX av (H - E • 1) κ β ψ w B C = XX av H κ β ψ w B C := by unfold XX; simp only [Tord_shift]
theorem KK_shift {I : Type} [Fintype I] {n : ℕ} [NeZero n] (av : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (E κ β : ℝ) (ψ : Lat n → I → Matrix m m ℝ) (w : I → I → ℝ → ℝ → ℝ) (h : Lat n → Fin 3 → ℝ) :
    KK av (H - E • 1) κ β ψ w h = KK av H κ β ψ w h := by unfold KK; simp only [XX_shift]
end Ground

section Sectors
variable {n : ℕ} [NeZero n]
theorem diag_fix {M : Type} [Fintype M] [DecidableEq M] (p : Finset M → Prop) (v : Finset M → ℝ) : proj p *ᵥ v = v ↔ ∀ ξ, v ξ ≠ 0 → p ξ := by
  unfold proj
  constructor
  · intro h ξ hξ; by_contra hp
    have := congrFun h ξ; rw [mulVec_diagonal, ite_eq_right hp, zero_mul] at this; exact hξ this.symm
  · intro h; funext ξ; rw [mulVec_diagonal]
    by_cases hp : p ξ
    · rw [ite_eq_left hp, one_mul]
    · rw [ite_eq_right hp, zero_mul]; by_contra h0; exact hp (h ξ fun h' => h0 h'.symm)

theorem card_Lat : Fintype.card (GD.Blk (fun _ : Fin 3 => n)) = (2 * n) ^ 3 := by
  show Fintype.card (Lat n) = _
  simp [ZMod.card]

theorem T_occ (ξ : Finset (MC n)) : oneLoc ξ ↔ ∀ (B : Lat n) (x : Fin 4), PG.occ (n := fun _ : Fin 3 => n) PG.pC PG.pC' ξ B x = 1 := by
  unfold oneLoc PG.occ
  refine forall_congr' fun B => forall_congr' fun x => ?_
  by_cases h1 : (toLex (B, PG.pC x) : MC n) ∈ ξ <;> by_cases h2 : (toLex (B, PG.pC' x) : MC n) ∈ ξ <;> simp [h1, h2]

theorem T_mob (ξ : Finset (MC n)) : (mob ξ : ℝ) = PG.mobC (n := fun _ : Fin 3 => n) ξ := by
  unfold mob PG.mobC
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun B _ => ?_
  rw [Fintype.sum_prod_type]; refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]; refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- **`PG.Clit PG.qC` is the projection onto exactly one localised electron on every plaquette.** -/
theorem T_constraint : (PG.Clit PG.qC : Matrix (Finset (MC n)) (Finset (MC n)) ℝ) = proj oneLoc := by
  obtain ⟨c1, c2⟩ := PG.Clit_symm_idem (n := fun _ : Fin 3 => n) (PG.good_C 0 0 0)
  have hd : (proj oneLoc : Matrix (Finset (MC n)) (Finset (MC n)) ℝ).IsSymm ∧ (proj oneLoc : Matrix (Finset (MC n)) (Finset (MC n)) ℝ) * proj oneLoc = proj oneLoc := by
    unfold proj; refine ⟨isSymm_diagonal _, ?_⟩
    rw [diagonal_mul_diagonal]; refine congrArg diagonal (funext fun ξ => ?_); split_ifs <;> simp
  refine proj_unique c1 c2 hd.1 hd.2 fun v => ?_
  rw [diag_fix]
  constructor
  · intro h ξ hξ; exact (T_occ ξ).2 (PG.Clit_glue_support h hξ)
  · intro h
    have e : v = ∑ ξ, v ξ • Pi.single ξ (1 : ℝ) := by funext η; simp [Finset.sum_apply, Pi.single_apply]
    rw [e, mulVec_sum]; refine sum_congr rfl fun ξ _ => ?_
    rw [mulVec_smul]
    by_cases h0 : v ξ = 0
    · rw [h0, zero_smul, zero_smul]
    · congr 1; exact PG.Clit_glue_fix ((T_occ ξ).1 (h ξ h0))

theorem card_eq {ξ : Finset (MC n)} (h : oneLoc ξ) : ξ.card = mob ξ + 4 * (2 * n) ^ 3 := by
  have h1 := PG.card_C (n := fun _ : Fin 3 => n) ((T_occ ξ).1 h)
  rw [← T_mob, card_Lat] at h1; exact_mod_cast h1

/-- The projection in `PG.GD_C`: one localised electron on every plaquette, and for `half = true` exactly `16 L³` mobile electrons. -/
theorem T_QC (half : Bool) : (PG.Qlit PG.qC half : Matrix (Finset (MC n)) (Finset (MC n)) ℝ) = proj fun ξ => oneLoc ξ ∧ (half = true → mob ξ = 16 * (2 * n) ^ 3) := by
  cases half
  · show PG.Clit PG.qC = _
    rw [T_constraint]; congr 1; funext ξ; simp
  · show PG.Clit PG.qC * PG.cardP (Fintype.card (GD.Blk (fun _ : Fin 3 => n) × PG.ModeC) / 2) = _
    rw [T_constraint, PG.half_C, card_Lat]
    unfold proj PG.cardP
    rw [diagonal_mul_diagonal]; refine congrArg diagonal (funext fun ξ => ?_)
    by_cases h : oneLoc ξ
    · have hc := card_eq h
      by_cases h2 : mob ξ = 16 * (2 * n) ^ 3
      · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left ⟨h, fun _ => h2⟩, one_mul]
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right fun h' => h2 (h'.2 rfl), one_mul]
    · rw [ite_eq_right h, zero_mul]; exact (ite_eq_right fun h' => h h'.1).symm

theorem T_QA (half : Bool) : (PG.Qlit (1 : GD.Bil PG.ModeA) half : Matrix (Finset (MA n)) (Finset (MA n)) ℝ) = proj fun ξ => half = true → ξ.card = 5 * (2 * n) ^ 3 := by
  cases half
  · show PG.Clit 1 = _
    rw [PG.Clit_one]; unfold proj; rw [← diagonal_one]; refine congrArg diagonal (funext fun ξ => ?_); simp
  · show PG.Clit 1 * PG.cardP (Fintype.card (GD.Blk (fun _ : Fin 3 => n) × PG.ModeA) / 2) = _
    rw [PG.Clit_one, one_mul, PG.half_A, card_Lat]
    unfold proj PG.cardP; refine congrArg diagonal (funext fun ξ => ?_)
    by_cases h : ξ.card = 5 * (2 * n) ^ 3 <;> simp [h]
end Sectors

section Letters
variable {n : ℕ} [NeZero n]
theorem T_letA (B : Lat n) (i : Bool ×ₗ Bool) : letter (aA n ann) (aA n cre) B i = (Real.sqrt 5)⁻¹ • PG.ψlit (n := fun _ : Fin 3 => n) PG.ωA B i := by
  have e1 : ∀ s, aA n ann B s = (Real.sqrt 5)⁻¹ • PG.orb PG.ωA (PG.cc B) s := fun s => by rw [PG.orbA]; unfold aA; congr 1; exact sum_congr rfl fun x _ => (T_ann _).symm
  have e2 : ∀ s, aA n cre B s = (Real.sqrt 5)⁻¹ • PG.orb PG.ωA (PG.cs B) s := fun s => by rw [PG.orbA]; unfold aA; congr 1; exact sum_congr rfl fun x _ => (T_cre _).symm
  unfold letter PG.ψlit
  simp only [e1, e2]
  by_cases h : ((B 0).val + (B 1).val + (B 2).val) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left ((even_iff B).2 h)]; split_ifs <;> rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((even_iff B).1 h')]; split_ifs
    · rfl
    · rw [smul_neg]
theorem T_letC (B : Lat n) (i : PG.OrbC ×ₗ Bool) : letter (aC n ann) (aC n cre) B i = PG.ψlit (n := fun _ : Fin 3 => n) PG.ωC B i := by
  have e1 : ∀ o, aC n ann B o = PG.orb PG.ωC (PG.cc B) o := fun o => by
    rw [PG.orbC]; unfold aC; refine sum_congr rfl fun x _ => ?_
    cases h : o.1 <;> simp only [← T_ann] <;> rfl
  have e2 : ∀ o, aC n cre B o = PG.orb PG.ωC (PG.cs B) o := fun o => by
    rw [PG.orbC]; unfold aC; refine sum_congr rfl fun x _ => ?_
    cases h : o.1 <;> simp only [← T_cre] <;> rfl
  unfold letter PG.ψlit
  simp only [e1, e2]
  by_cases h : ((B 0).val + (B 1).val + (B 2).val) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left ((even_iff B).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((even_iff B).1 h')]
end Letters

/-! ## THE THEOREMS IN TEXTBOOK FORM -/

section Final
variable (n : ℕ) [NeZero n]

/-- **Model A, `T > 0`.** `κ = (5λ)²`, letters of the normalised orbitals `â_s`; `half = true`: exactly `5 L³` electrons.  This is (F2) of the paper: `|w|² = ∑ ∬ (5λ)² w²`. -/
theorem modelA_GD (t U : ℝ) {lam : ℝ} (hl : 0 ≤ lam) (half : Bool) {Θ : ℝ} (hΘ : 0 < Θ) {w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Allowed Θ w) (h : Lat n → Fin 3 → ℝ) :
    let P : Matrix (Finset (MA n)) (Finset (MA n)) ℝ := proj fun ξ => half = true → ξ.card = 5 * (2 * n) ^ 3
    let Z := trace (P * NormedSpace.exp (-Θ • HA n t lam U))
    0 < Z ∧ KK (fun X => Z⁻¹ * trace (P * NormedSpace.exp (-Θ • HA n t lam U) * X)) (HA n t lam U) ((5 * lam) ^ 2) Θ (letter (aA n ann) (aA n cre)) w h
      ≤ 1 / 2 * ((5 * lam) ^ 2 * sq Θ w) * ∑ B, ∑ μ, h B μ ^ 2 := by
  intro P Z
  obtain ⟨h1, h2⟩ := PG.GD_A (n := fun _ : Fin 3 => n) t U hl half hΘ (weight_smul hw 5) (fun b => h b.1 b.2)
  rw [T_QA, T_HA] at h1 h2
  refine ⟨h1, ?_⟩
  have h5 : (Real.sqrt 5)⁻¹ ^ 4 = 1 / 25 := by
    have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [inv_pow, show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, this]; norm_num
  have k := KK_eq P (HA n t lam U) Z⁻¹ ((5 * lam) ^ 2) (Real.sqrt 5)⁻¹ 5 lam Θ (by rw [h5]; ring) (PG.ψlit (n := fun _ : Fin 3 => n) PG.ωA) w h
  have e : letter (aA n ann) (aA n cre) = fun (B : Lat n) i => (Real.sqrt 5)⁻¹ • PG.ψlit (n := fun _ : Fin 3 => n) PG.ωA B i := by funext B i; exact T_letA B i
  rw [e]
  refine (k.ge.trans h2).trans (le_of_eq ?_); rw [sq_eq lam 5 Θ w, bnd_sum fun b => h b.1 b.2 ^ 2]; ring

/-- **The d-wave model, `T > 0`** (Proposition 3.4): on states with one localised electron on each plaquette; `half = true`: exactly `16 L³` mobile electrons. -/
theorem dwave_GD (U V tp : ℝ) {lam : ℝ} (hl : 0 < lam) (half : Bool) {Θ : ℝ} (hΘ : 0 < Θ) {w : PG.OrbC ×ₗ Bool → PG.OrbC ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Allowed Θ w)
    (h : Lat n → Fin 3 → ℝ) :
    let P : Matrix (Finset (MC n)) (Finset (MC n)) ℝ := proj fun ξ => oneLoc ξ ∧ (half = true → mob ξ = 16 * (2 * n) ^ 3)
    let Z := trace (P * NormedSpace.exp (-Θ • HC n U V tp lam))
    0 < Z ∧ KK (fun X => Z⁻¹ * trace (P * NormedSpace.exp (-Θ • HC n U V tp lam) * X)) (HC n U V tp lam) 1 Θ (letter (aC n ann) (aC n cre)) w h
      ≤ 1 / (2 * lam ^ 2) * sq Θ w * ∑ B, ∑ μ, h B μ ^ 2 := by
  intro P Z
  obtain ⟨h1, h2⟩ := PG.GD_C (n := fun _ : Fin 3 => n) U V tp hl.le half hΘ (weight_smul hw (1 / lam ^ 2)) (fun b => h b.1 b.2)
  rw [T_QC, T_HC] at h1 h2
  refine ⟨h1, ?_⟩
  have hl' : lam ≠ 0 := hl.ne'
  have k := KK_eq P (HC n U V tp lam) Z⁻¹ 1 1 (1 / lam ^ 2) lam Θ (by field_simp) (PG.ψlit (n := fun _ : Fin 3 => n) PG.ωC) w h
  have e : letter (aC n ann) (aC n cre) = fun (B : Lat n) i => (1 : ℝ) • PG.ψlit (n := fun _ : Fin 3 => n) PG.ωC B i := by funext B i; rw [one_smul]; exact T_letC B i
  rw [e]
  refine (k.ge.trans h2).trans (le_of_eq ?_); rw [sq_eq lam (1 / lam ^ 2) Θ w, bnd_sum fun b => h b.1 b.2 ^ 2]; field_simp

/-- **Model A, `T = 0`.** `E0` is an eigenvalue with `5 L³` electrons and the lowest eigenvalue for all numbers of electrons, so `E(N) ≥ E(5 L³)`; and Gaussian domination holds for
the average over the ground states with `5 L³` electrons, for weights on any square `(0,τ]²`.  No other trace of `τ`: the operators are `e^{tH} O e^{-tH}`. -/
theorem modelA_ground (t U : ℝ) {lam : ℝ} (hl : 0 ≤ lam) : ∃ E0 : ℝ,
    (∃ v : Finset (MA n) → ℝ, v ≠ 0 ∧ (∀ ξ, v ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3) ∧ HA n t lam U *ᵥ v = E0 • v) ∧
    (∀ (E : ℝ) (v : Finset (MA n) → ℝ), v ≠ 0 → HA n t lam U *ᵥ v = E • v → E0 ≤ E) ∧
    ∀ P0 : Matrix (Finset (MA n)) (Finset (MA n)) ℝ, P0.IsSymm → P0 * P0 = P0 →
      (∀ v, P0 *ᵥ v = v ↔ (∀ ξ, v ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3) ∧ HA n t lam U *ᵥ v = E0 • v) →
      0 < trace P0 ∧ ∀ τ : ℝ, 0 < τ → ∀ w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ, Allowed τ w → ∀ h : Lat n → Fin 3 → ℝ,
        KK (fun X => (trace P0)⁻¹ * trace (P0 * X)) (HA n t lam U) ((5 * lam) ^ 2) τ (letter (aA n ann) (aA n cre)) w h ≤ 1 / 2 * ((5 * lam) ^ 2 * sq τ w) * ∑ B, ∑ μ, h B μ ^ 2 := by
  obtain ⟨E0, P, p1, p2, p3, p4, p5, p6⟩ := PG.ground_A (n := fun _ : Fin 3 => n) t U hl
  rw [T_HA] at p4 p5 p6
  have hsec : ∀ v : Finset (MA n) → ℝ, (∀ ξ, ξ.card ≠ 5 * Fintype.card (GD.Blk (fun _ : Fin 3 => n)) → v ξ = 0) ↔ ∀ ξ, v ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3 := fun v => by
    rw [card_Lat]; exact forall_congr' fun ξ => ⟨fun h h0 => by_contra fun h' => h0 (h h'), fun h h' => by_contra fun h0 => h' (h h0)⟩
  have hsym : (HA n t lam U).IsSymm := by
    rw [← T_HA, PG.HA_eq]; exact PG.Hlit_symm (PG.Good.of_one (PG.symm_A t U) (PG.num_A t U) PG.ωA) _
  refine ⟨E0, ?_, fun E v hv hE => ?_, fun P0 q1 q2 q3 => ?_⟩
  · have hP : P ≠ 0 := fun h0 => by rw [h0, trace_zero] at p3; exact lt_irrefl _ p3
    obtain ⟨u, hu⟩ : ∃ u, P *ᵥ u ≠ 0 := by by_contra hc; push Not at hc; exact hP (mat_ext fun v => by rw [hc v, zero_mulVec])
    have := (p4 (P *ᵥ u)).1 (by rw [mulVec_mulVec, p2])
    exact ⟨_, hu, (hsec _).1 this.1, this.2⟩
  · have h5 := p5 v
    rw [hE, dotProduct_smul, smul_eq_mul] at h5
    have h6 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg _) fun h => hv (dotProduct_self_eq_zero.1 h.symm)
    exact le_of_mul_le_mul_right h5 h6
  · have hPP : P0 = P := proj_unique q1 q2 p1 p2 fun v => by rw [q3, p4, hsec]
    subst hPP
    refine ⟨p3, fun τ hτ w hw h => ?_⟩
    have h2 := p6 τ hτ _ (weight_smul hw 5) (fun b => h b.1 b.2)
    have h5 : (Real.sqrt 5)⁻¹ ^ 4 = 1 / 25 := by
      have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      rw [inv_pow, show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, this]; norm_num
    have k := KK_eq P0 (HA n t lam U - E0 • 1) (trace P0)⁻¹ ((5 * lam) ^ 2) (Real.sqrt 5)⁻¹ 5 lam τ (by rw [h5]; ring) (PG.ψlit (n := fun _ : Fin 3 => n) PG.ωA) w h
    rw [P0_exp q1 q2 hsym fun v hv => ((q3 v).1 hv).2, KK_shift] at k
    have e : letter (aA n ann) (aA n cre) = fun (B : Lat n) i => (Real.sqrt 5)⁻¹ • PG.ψlit (n := fun _ : Fin 3 => n) PG.ωA B i := by funext B i; exact T_letA B i
    rw [e]
    refine (k.ge.trans h2).trans (le_of_eq ?_); rw [sq_eq lam 5 τ w, bnd_sum fun b => h b.1 b.2 ^ 2]; ring

/-- **The d-wave model, `T = 0`** (Proposition 3.4, ground states): `E(N') ≥ E(16 L³)` for every number `N'` of mobile electrons, and Gaussian domination for the average over the ground
states with `16 L³` mobile electrons and one localised electron on each plaquette. -/
theorem dwave_ground (U V tp : ℝ) {lam : ℝ} (hl : 0 < lam) : ∃ E0 : ℝ,
    (∃ v : Finset (MC n) → ℝ, v ≠ 0 ∧ (∀ ξ, v ξ ≠ 0 → oneLoc ξ ∧ mob ξ = 16 * (2 * n) ^ 3) ∧ HC n U V tp lam *ᵥ v = E0 • v) ∧
    (∀ (E : ℝ) (v : Finset (MC n) → ℝ), v ≠ 0 → (∀ ξ, v ξ ≠ 0 → oneLoc ξ) → HC n U V tp lam *ᵥ v = E • v → E0 ≤ E) ∧
    ∀ P0 : Matrix (Finset (MC n)) (Finset (MC n)) ℝ, P0.IsSymm → P0 * P0 = P0 →
      (∀ v, P0 *ᵥ v = v ↔ (∀ ξ, v ξ ≠ 0 → oneLoc ξ ∧ mob ξ = 16 * (2 * n) ^ 3) ∧ HC n U V tp lam *ᵥ v = E0 • v) →
      0 < trace P0 ∧ ∀ τ : ℝ, 0 < τ → ∀ w : PG.OrbC ×ₗ Bool → PG.OrbC ×ₗ Bool → ℝ → ℝ → ℝ, Allowed τ w → ∀ h : Lat n → Fin 3 → ℝ,
        KK (fun X => (trace P0)⁻¹ * trace (P0 * X)) (HC n U V tp lam) 1 τ (letter (aC n ann) (aC n cre)) w h ≤ 1 / (2 * lam ^ 2) * sq τ w * ∑ B, ∑ μ, h B μ ^ 2 := by
  obtain ⟨E0, P, p1, p2, p3, p4, p5, p6⟩ := PG.ground_C_mobile (n := fun _ : Fin 3 => n) U V tp hl.le
  rw [T_HC] at p4 p5 p6
  have hsec : ∀ v : Finset (MC n) → ℝ, ((PG.Clit PG.qC : Matrix (Finset (MC n)) (Finset (MC n)) ℝ) *ᵥ v = v ∧
      (∀ ξ, v ξ ≠ 0 → PG.mobC (n := fun _ : Fin 3 => n) ξ = 16 * Fintype.card (GD.Blk (fun _ : Fin 3 => n)))) ↔ ∀ ξ, v ξ ≠ 0 → oneLoc ξ ∧ mob ξ = 16 * (2 * n) ^ 3 := fun v => by
    rw [T_constraint, diag_fix, card_Lat, ← forall_and]
    refine forall_congr' fun ξ => ?_
    rw [← imp_and, ← T_mob]
    refine imp_congr_right fun _ => and_congr_right fun _ => ?_
    exact_mod_cast Iff.rfl
  have hsym : (HC n U V tp lam).IsSymm := by rw [← T_HC, PG.HC_eq]; exact PG.Hlit_symm (PG.good_C U V tp) _
  refine ⟨E0, ?_, fun E v hv h1 hE => ?_, fun P0 q1 q2 q3 => ?_⟩
  · have hP : P ≠ 0 := fun h0 => by rw [h0, trace_zero] at p3; exact lt_irrefl _ p3
    obtain ⟨u, hu⟩ : ∃ u, P *ᵥ u ≠ 0 := by by_contra hc; push Not at hc; exact hP (mat_ext fun v => by rw [hc v, zero_mulVec])
    have := (p4 (P *ᵥ u)).1 (by rw [mulVec_mulVec, p2])
    exact ⟨_, hu, (hsec _).1 ⟨this.1, this.2.1⟩, this.2.2⟩
  · have h5 := p5 v (by rw [T_constraint, diag_fix]; exact h1)
    rw [hE, dotProduct_smul, smul_eq_mul] at h5
    have h6 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg _) fun h => hv (dotProduct_self_eq_zero.1 h.symm)
    exact le_of_mul_le_mul_right h5 h6
  · have hPP : P0 = P := proj_unique q1 q2 p1 p2 fun v => by rw [q3, p4, ← hsec, and_assoc]
    subst hPP
    refine ⟨p3, fun τ hτ w hw h => ?_⟩
    have h2 := p6 τ hτ _ (weight_smul hw (1 / lam ^ 2)) (fun b => h b.1 b.2)
    have hl' : lam ≠ 0 := hl.ne'
    have k := KK_eq P0 (HC n U V tp lam - E0 • 1) (trace P0)⁻¹ 1 1 (1 / lam ^ 2) lam τ (by field_simp) (PG.ψlit (n := fun _ : Fin 3 => n) PG.ωC) w h
    rw [P0_exp q1 q2 hsym fun v hv => ((q3 v).1 hv).2, KK_shift] at k
    have e : letter (aC n ann) (aC n cre) = fun (B : Lat n) i => (1 : ℝ) • PG.ψlit (n := fun _ : Fin 3 => n) PG.ωC B i := by funext B i; rw [one_smul]; exact T_letC B i
    rw [e]
    refine (k.ge.trans h2).trans (le_of_eq ?_); rw [sq_eq lam (1 / lam ^ 2) τ w, bnd_sum fun b => h b.1 b.2 ^ 2]; field_simp
end Final

/-! ## The weights that the papers use are allowed -/

section PaperWeight
theorem off_line (a b c : ℝ) (hb : b ≠ 0) : ∀ᵐ p : ℝ × ℝ, a * p.1 + b * p.2 ≠ c := by
  have hm : MeasurableSet {p : ℝ × ℝ | a * p.1 + b * p.2 = c} := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have h0 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun x => ?_
    refine measure_mono_null (t := {(c - a * x) / b}) (fun y hy => ?_) (measure_singleton _)
    have : a * x + b * y = c := hy
    rw [Set.mem_singleton_iff, eq_div_iff hb]; linarith
  exact measure_eq_zero_iff_ae_notMem.1 h0

/-- `ρ(t - t')` if `0 < t - t' ≤ ℓ` and the centre `(t + t')/2` lies in `[u, v]`, and `0` otherwise. -/
def bump (ρ : ℝ → ℝ) (l u v t t' : ℝ) : ℝ := if 0 < t - t' ∧ t - t' ≤ l ∧ u ≤ (t + t') / 2 ∧ (t + t') / 2 ≤ v then ρ (t - t') else 0

theorem bump_cont {ρ : ℝ → ℝ} (hρ : Continuous ρ) (l u v : ℝ) {p : ℝ × ℝ} (h1 : 1 * p.1 + (-1) * p.2 ≠ 0) (h2 : 1 * p.1 + (-1) * p.2 ≠ l)
    (h3 : (1 / 2) * p.1 + (1 / 2) * p.2 ≠ u) (h4 : (1 / 2) * p.1 + (1 / 2) * p.2 ≠ v) : ContinuousAt (fun p : ℝ × ℝ => bump ρ l u v p.1 p.2) p := by
  have c1 : Continuous fun p : ℝ × ℝ => p.1 - p.2 := by fun_prop
  have c2 : Continuous fun p : ℝ × ℝ => (p.1 + p.2) / 2 := by fun_prop
  have hr : ContinuousAt (fun p : ℝ × ℝ => ρ (p.1 - p.2)) p := (hρ.comp c1).continuousAt
  have zero : (∀ᶠ q : ℝ × ℝ in nhds p, ¬ (0 < q.1 - q.2 ∧ q.1 - q.2 ≤ l ∧ u ≤ (q.1 + q.2) / 2 ∧ (q.1 + q.2) / 2 ≤ v)) → ContinuousAt (fun p : ℝ × ℝ => bump ρ l u v p.1 p.2) p := fun h => by
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h] with q hq; unfold bump; rw [ite_eq_right hq]
  rcases lt_or_gt_of_ne h1 with a | a
  · refine zero ?_; filter_upwards [c1.continuousAt.eventually_lt_const (show p.1 - p.2 < 0 by linarith)] with q hq h; linarith [h.1]
  rcases lt_or_gt_of_ne h2 with b | b
  swap
  · refine zero ?_; filter_upwards [c1.continuousAt.eventually_const_lt (show l < p.1 - p.2 by linarith)] with q hq h; linarith [h.2.1]
  rcases lt_or_gt_of_ne h3 with e | e
  · refine zero ?_; filter_upwards [c2.continuousAt.eventually_lt_const (show (p.1 + p.2) / 2 < u by linarith)] with q hq h; linarith [h.2.2.1]
  rcases lt_or_gt_of_ne h4 with f | f
  swap
  · refine zero ?_; filter_upwards [c2.continuousAt.eventually_const_lt (show v < (p.1 + p.2) / 2 by linarith)] with q hq h; linarith [h.2.2.2]
  refine hr.congr ?_
  filter_upwards [c1.continuousAt.eventually_const_lt (show 0 < p.1 - p.2 by linarith), c1.continuousAt.eventually_lt_const (show p.1 - p.2 < l by linarith),
    c2.continuousAt.eventually_const_lt (show u < (p.1 + p.2) / 2 by linarith), c2.continuousAt.eventually_lt_const (show (p.1 + p.2) / 2 < v by linarith)] with q q1 q2 q3 q4
  unfold bump; rw [ite_eq_left ⟨q1, q2.le, q3.le, q4.le⟩]

/-- **The weight of the papers for the ground state**, `η(i,j) ρ(t - t')` for `0 < t - t' ≤ ℓ` with the centre of the word in `[ℓ/2, Θ - ℓ/2]` (any interval `[u,v]`),
extended antisymmetrically, is allowed for every continuous `ρ` and every matrix `η`. -/
theorem paper_weight {I : Type} [Fintype I] (η : I → I → ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (l u v β : ℝ) :
    Allowed β (fun i j t t' => η i j * bump ρ l u v t t' - η j i * bump ρ l u v t' t) := by
  refine ⟨fun i j t t' => by ring, ?_, fun i j => ?_⟩
  · obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 l) hρ.continuousOn
    have hb : ∀ t t', |bump ρ l u v t t'| ≤ max c 0 := fun t t' => by
      unfold bump; split_ifs with h
      · exact (hc _ ⟨h.1.le, h.2.1⟩).trans (le_max_left _ _)
      · rw [abs_zero]; exact le_max_right _ _
    have hs : ∀ i j, |η i j| ≤ ∑ a, ∑ b, |η a b| := fun i j =>
      (single_le_sum (f := fun b => |η i b|) (fun b _ => abs_nonneg _) (mem_univ j)).trans (single_le_sum (f := fun a => ∑ b, |η a b|) (fun a _ => sum_nonneg fun b _ => abs_nonneg _) (mem_univ i))
    refine ⟨2 * ((∑ a, ∑ b, |η a b|) * max c 0), fun i j t t' => ?_⟩
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul (hs i j) (hb t t') (abs_nonneg _) (sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg _)
    have b := mul_le_mul (hs j i) (hb t' t) (abs_nonneg _) (sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg _)
    linarith
  · filter_upwards [off_line 1 (-1) 0 (by norm_num), off_line 1 (-1) l (by norm_num), off_line 1 (-1) (-l) (by norm_num), off_line (1 / 2) (1 / 2) u (by norm_num),
      off_line (1 / 2) (1 / 2) v (by norm_num)] with p a b b' c d _
    have k1 := bump_cont hρ l u v a b c d
    have k2 : ContinuousAt (fun p : ℝ × ℝ => bump ρ l u v p.2 p.1) p :=
      ContinuousAt.comp (f := Prod.swap) (g := fun q : ℝ × ℝ => bump ρ l u v q.1 q.2)
        (bump_cont hρ l u v (p := p.swap) (fun h => a (by simp only [Prod.fst_swap, Prod.snd_swap] at h; linarith)) (fun h => b' (by simp only [Prod.fst_swap, Prod.snd_swap] at h; linarith))
          (fun h => c (by simp only [Prod.fst_swap, Prod.snd_swap] at h; linarith)) (fun h => d (by simp only [Prod.fst_swap, Prod.snd_swap] at h; linarith))) continuous_swap.continuousAt
    exact (continuousAt_const.mul k1).sub (continuousAt_const.mul k2)
end PaperWeight

end Paper
