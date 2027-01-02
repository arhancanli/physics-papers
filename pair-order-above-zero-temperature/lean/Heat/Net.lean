import Heat.Jet
import Heat.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FunProp

/-!
# A network of real tensors, and its reflection

`Net`: every vertex carries a state in `Ω` with a real weight `F`; the bond `b` sees the labels `p b (ω (tl b))` and `q b (ω (hd b))` in `W`. Between the two
labels stands the operator `1 + ε h_b R + (ε² / 2) h_b² R²` with a real antisymmetric `R` (`jet`), which is orthogonal up to the order `ε³`.
`Net.Z h` is the sum over all states, as a jet in `ε`.
`Mirror`: a reflection of the network. `Mirror.step`: `2 Z(h)'' ≤ Z(h^l)'' + Z(h^r)''`. `Net.nonpos`: if every bond is cut by some mirror, `Z(h)'' ≤ 0`.
-/

open Finset Matrix

namespace Heat

variable {V B Ω W : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype Ω] [DecidableEq Ω] [Fintype W] [DecidableEq W]

/-- `1 + ε h R + (ε²/2) h² R²`. -/
noncomputable def jet (R : Matrix W W ℝ) (h : ℝ) (m n : W) : Jet := ⟨if m = n then 1 else 0, h * R m n, h ^ 2 * (R * R) m n⟩

theorem jet_zero (R : Matrix W W ℝ) (m n : W) : jet R 0 m n = if m = n then 1 else 0 := by
  unfold jet; split_ifs <;> ext <;> simp

theorem sq_symm {R : Matrix W W ℝ} (hR : Rᵀ = -R) (m n : W) : (R * R) m n = (R * R) n m := by
  have : (R * R)ᵀ = R * R := by rw [transpose_mul, hR, neg_mul_neg]
  exact (congrFun (congrFun this n) m)

theorem anti_apply {R : Matrix W W ℝ} (hR : Rᵀ = -R) (m n : W) : R n m = - R m n := congrFun (congrFun hR m) n

theorem jet_neg {R : Matrix W W ℝ} (hR : Rᵀ = -R) (h : ℝ) (m n : W) : jet R (-h) n m = jet R h m n := by
  unfold jet; rw [sq_symm hR n m, anti_apply hR m n]
  ext
  · simp only [eq_comm]
  · simp
  · simp

theorem jet_orth {R : Matrix W W ℝ} (hR : Rᵀ = -R) (h : ℝ) (m n : W) : ∑ k, jet R h k m * jet R h k n = if m = n then 1 else 0 := by
  have e0 : (if m = n then (1 : Jet) else 0) = ⟨if m = n then 1 else 0, 0, 0⟩ := by split_ifs <;> rfl
  rw [e0]; ext
  · rw [Jet.sum0]; rcases eq_or_ne m n with e | e
    · subst e; simp [jet]
    · simp [jet, e, e.symm]
  · rw [Jet.sum1]; simp only [jet, Jet.mul1, sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [anti_apply hR m n]; ring
  · rw [Jet.sum2]
    simp only [jet, Jet.mul2, sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, sum_ite_eq', mem_univ, if_true]
    have : ∑ k, 2 * (h * R k m * (h * R k n)) = -(2 * h ^ 2 * (R * R) m n) := by
      rw [Matrix.mul_apply, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [anti_apply hR m k]; ring
    rw [this, sq_symm hR n m]; ring

/-- The network. -/
structure Net (V B Ω W : Type) where
  F : Ω → ℝ
  tl : B → V
  hd : B → V
  p : B → Ω → W
  q : B → Ω → W
  R : Matrix W W ℝ

/-- One term of the sum. -/
noncomputable def Net.term (N : Net V B Ω W) (h : B → ℝ) (ω : V → Ω) : Jet :=
  Jet.con (∏ x, N.F (ω x)) * ∏ b, jet N.R (h b) (N.p b (ω (N.tl b))) (N.q b (ω (N.hd b)))
/-- The sum over all states. -/
noncomputable def Net.Z (N : Net V B Ω W) (h : B → ℝ) : Jet := ∑ ω : V → Ω, N.term h ω

/-- A reflection of the network. Bonds with `flip b` are perpendicular to the plane: the reflection exchanges their ends. -/
structure Mirror (N : Net V B Ω W) extends GD.Reflection B where
  r : V → V
  left : V → Bool
  Θ : Ω → Ω
  ρ : B → W → W
  flip : B → Bool
  rr : ∀ x, r (r x) = x
  left_r : ∀ x, left (r x) = !left x
  F_Θ : ∀ ω, N.F (Θ ω) = N.F ω
  ΘΘ : ∀ ω, Θ (Θ ω) = ω
  s_flip : ∀ b, s b = if flip b then -1 else 1
  side_left : ∀ b, side b = -1 → left (N.tl b) = true ∧ left (N.hd b) = true
  tl_keep : ∀ b, flip b = false → N.tl (θ b) = r (N.tl b) ∧ N.hd (θ b) = r (N.hd b)
  tl_flip : ∀ b, flip b = true → N.tl (θ b) = r (N.hd b) ∧ N.hd (θ b) = r (N.tl b)
  p_keep : ∀ b ω, flip b = false → N.p b (Θ ω) = ρ b (N.p (θ b) ω) ∧ N.q b (Θ ω) = ρ b (N.q (θ b) ω)
  p_flip : ∀ b ω, flip b = true → N.p b (Θ ω) = N.q (θ b) ω ∧ N.q b (Θ ω) = N.p (θ b) ω
  ρ_inj : ∀ b, Function.Injective (ρ b)
  R_ρ : ∀ b m n, N.R (ρ b m) (ρ b n) = N.R m n
  cut : ∀ b, side b = 0 → θ b = b ∧ flip b = true ∧ N.hd b = r (N.tl b)

namespace Mirror
variable {N : Net V B Ω W} (M : Mirror N)

theorem jet_ρ (b : B) (h : ℝ) (m n : W) : jet N.R h (M.ρ b m) (M.ρ b n) = jet N.R h m n := by
  have hb : Function.Bijective (M.ρ b) := Finite.injective_iff_bijective.1 (M.ρ_inj b)
  have h2 : (N.R * N.R) (M.ρ b m) (M.ρ b n) = (N.R * N.R) m n := by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← hb.sum_comp fun k => N.R (M.ρ b m) k * N.R k (M.ρ b n)]
    exact sum_congr rfl fun k _ => by rw [M.R_ρ, M.R_ρ]
  unfold jet; rw [h2, M.R_ρ]; simp only [(M.ρ_inj b).eq_iff]

/-- The reflected state. -/
def mir (ω : V → Ω) (x : V) : Ω := M.Θ (ω (M.r x))
/-- The reflected field. -/
def rf (h : B → ℝ) (b : B) : ℝ := M.s b * h (M.θ b)
/-- Everything on the left. -/
noncomputable def lhalf (h : B → ℝ) (ω : V → Ω) : Jet := Jet.con (∏ x ∈ univ.filter (fun x => M.left x = true), N.F (ω x))
  * ∏ b ∈ univ.filter (fun b => M.side b = -1), jet N.R (h b) (N.p b (ω (N.tl b))) (N.q b (ω (N.hd b)))
/-- The label of a cut bond on the left. -/
def lab (b : B) (ω : V → Ω) : W := if M.left (N.tl b) = true then N.p b (ω (N.tl b)) else N.q b (ω (N.hd b))
/-- The orientation of a cut bond. -/
def sg (b : B) : ℝ := if M.left (N.tl b) = true then 1 else -1

theorem right_factor (hR : N.Rᵀ = -N.R) (h : B → ℝ) (ω : V → Ω) (b : B) :
    jet N.R (h (M.θ b)) (N.p (M.θ b) (ω (N.tl (M.θ b)))) (N.q (M.θ b) (ω (N.hd (M.θ b))))
      = jet N.R (M.rf h b) (N.p b (M.mir ω (N.tl b))) (N.q b (M.mir ω (N.hd b))) := by
  unfold rf mir; rw [M.s_flip]
  cases hf : M.flip b with
  | false =>
    obtain ⟨h1, h2⟩ := M.tl_keep b hf
    rw [(M.p_keep b _ hf).1, (M.p_keep b _ hf).2, M.jet_ρ, h1, h2]; simp
  | true =>
    obtain ⟨h1, h2⟩ := M.tl_flip b hf
    rw [(M.p_flip b _ hf).1, (M.p_flip b _ hf).2, h1, h2, ← jet_neg hR]; simp

theorem cut_factor (hR : N.Rᵀ = -N.R) (h : B → ℝ) (ω : V → Ω) (b : B) (hb : M.side b = 0) :
    jet N.R (h b) (N.p b (ω (N.tl b))) (N.q b (ω (N.hd b))) = jet N.R (M.sg b * h b) (M.lab b ω) (M.lab b (M.mir ω)) := by
  obtain ⟨h1, h2, h3⟩ := M.cut b hb
  have h4 : N.tl b = M.r (N.hd b) := by rw [h3, M.rr]
  unfold sg lab mir
  by_cases hl : M.left (N.tl b) = true
  · simp only [hl, if_true, one_mul]; rw [(M.p_flip b _ h2).1, h1, ← h3]
  · simp only [hl]; rw [(M.p_flip b _ h2).2, h1, ← h4, ← jet_neg hR]; simp

theorem split_bonds (f : B → Jet) : ∏ b, f b = (∏ b ∈ univ.filter (fun b => M.side b = -1), f b)
    * (∏ b ∈ univ.filter (fun b => M.side b = -1), f (M.θ b)) * ∏ b ∈ univ.filter (fun b => M.side b = 0), f b := by
  have e : ∏ b ∈ univ.filter (fun b => M.side b = -1), f (M.θ b) = ∏ b ∈ univ.filter (fun b => M.side b = 1), f b := by
    refine prod_nbij' M.θ M.θ ?_ ?_ (fun b _ => M.invol b) (fun b _ => M.invol b) (fun _ _ => rfl)
    · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb ⊢; rw [M.side_θ, hb]; decide
    · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb ⊢; rw [M.side_θ, hb]
  rw [e, prod_filter, prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  generalize M.side b = a
  have tri : ∀ x : SignType, x = -1 ∨ x = 0 ∨ x = 1 := by decide
  rcases tri a with rfl | rfl | rfl
  · rw [if_pos rfl, if_neg (by decide), if_neg (by decide)]; simp
  · rw [if_neg (by decide), if_neg (by decide), if_pos rfl]; simp
  · rw [if_neg (by decide), if_pos rfl, if_neg (by decide)]; simp

theorem term_split (hR : N.Rᵀ = -N.R) (h : B → ℝ) (ω : V → Ω) : N.term h ω = M.lhalf h ω * M.lhalf (M.rf h) (M.mir ω)
    * ∏ b ∈ univ.filter (fun b => M.side b = 0), jet N.R (M.sg b * h b) (M.lab b ω) (M.lab b (M.mir ω)) := by
  have hv : ∏ x, N.F (ω x) = (∏ x ∈ univ.filter (fun x => M.left x = true), N.F (ω x))
      * ∏ x ∈ univ.filter (fun x => M.left x = true), N.F (M.mir ω x) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun x => M.left x = true)]
    congr 1
    refine prod_nbij' M.r M.r ?_ ?_ (fun x _ => M.rr x) (fun x _ => M.rr x) ?_
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [M.left_r]; simpa using hx
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [M.left_r, hx]; decide
    · intro x _; unfold mir; rw [M.F_Θ, M.rr]
  have h3 : ∏ b ∈ univ.filter (fun b => M.side b = 0), jet N.R (h b) (N.p b (ω (N.tl b))) (N.q b (ω (N.hd b)))
      = ∏ b ∈ univ.filter (fun b => M.side b = 0), jet N.R (M.sg b * h b) (M.lab b ω) (M.lab b (M.mir ω)) :=
    prod_congr rfl fun b hb => M.cut_factor hR h ω b (mem_filter.1 hb).2
  unfold Net.term lhalf
  rw [hv, map_mul, M.split_bonds, h3]
  simp only [M.right_factor hR]
  ring

/-- States on the left half. -/
abbrev Half := {x : V // M.left x = true} → Ω

/-- `σ` on the left, the mirror image of `τ` on the right. -/
def glue (σ τ : M.Half) (x : V) : Ω :=
  if hx : M.left x = true then σ ⟨x, hx⟩ else M.Θ (τ ⟨M.r x, by rw [M.left_r]; simpa using hx⟩)

theorem glue_bij : Function.Bijective fun z : M.Half × M.Half => M.glue z.1 z.2 := by
  constructor
  · rintro ⟨σ, τ⟩ ⟨σ', τ'⟩ h
    have h : ∀ x, M.glue σ τ x = M.glue σ' τ' x := fun x => congrFun h x
    refine Prod.ext (funext fun ⟨x, hx⟩ => ?_) (funext fun ⟨x, hx⟩ => ?_)
    · have := h x; unfold glue at this; rwa [dif_pos hx, dif_pos hx] at this
    · have hn : ¬ M.left (M.r x) = true := by rw [M.left_r, hx]; decide
      have := congrArg M.Θ (h (M.r x)); unfold glue at this; rw [dif_neg hn, dif_neg hn, M.ΘΘ, M.ΘΘ] at this
      simpa only [M.rr] using this
  · intro ω
    refine ⟨(fun x => ω x.1, fun x => M.Θ (ω (M.r x.1))), funext fun x => ?_⟩
    change M.glue _ _ x = ω x
    unfold glue; split_ifs with hx
    · rfl
    · simp only [M.ΘΘ, M.rr]

theorem mir_glue (σ τ : M.Half) : M.mir (M.glue σ τ) = M.glue τ σ := by
  funext x; unfold mir glue
  by_cases hx : M.left x = true
  · have hn : ¬ M.left (M.r x) = true := by rw [M.left_r, hx]; decide
    rw [dif_neg hn, dif_pos hx, M.ΘΘ]; simp only [M.rr]
  · have hn : M.left (M.r x) = true := by rw [M.left_r]; simpa using hx
    rw [dif_pos hn, dif_neg hx]

theorem glue_left (σ τ τ' : M.Half) {x : V} (hx : M.left x = true) : M.glue σ τ x = M.glue σ τ' x := by
  unfold glue; rw [dif_pos hx, dif_pos hx]

theorem lhalf_glue (h : B → ℝ) (σ τ τ' : M.Half) : M.lhalf h (M.glue σ τ) = M.lhalf h (M.glue σ τ') := by
  unfold lhalf; congr 1
  · congr 1; exact prod_congr rfl fun x hx => by rw [M.glue_left σ τ τ' (mem_filter.1 hx).2]
  · refine prod_congr rfl fun b hb => ?_
    obtain ⟨h1, h2⟩ := M.side_left b (mem_filter.1 hb).2
    rw [M.glue_left σ τ τ' h1, M.glue_left σ τ τ' h2]

theorem lab_glue {b : B} (hb : M.side b = 0) (σ τ τ' : M.Half) : M.lab b (M.glue σ τ) = M.lab b (M.glue σ τ') := by
  unfold lab
  by_cases hl : M.left (N.tl b) = true
  · simp only [hl, if_true]; rw [M.glue_left σ τ τ' hl]
  · simp only [hl, Bool.false_eq_true, if_false]
    have : M.left (N.hd b) = true := by rw [(M.cut b hb).2.2, M.left_r]; simpa using hl
    rw [M.glue_left σ τ τ' this]

/-- The cut bonds. -/
abbrev Cut := {b : B // M.side b = 0}
/-- The labels on the cut bonds. -/
def labs (σ : M.Half) (b : M.Cut) : W := M.lab b.1 (M.glue σ σ)
/-- The vector of the left half. -/
noncomputable def vec (h : B → ℝ) (α : M.Cut → W) : Jet := ∑ σ : M.Half, if M.labs σ = α then M.lhalf h (M.glue σ σ) else 0
/-- The operator on the cut bonds. -/
noncomputable def ker (h : B → ℝ) : Matrix (M.Cut → W) (M.Cut → W) Jet := fun α β => ∏ b : M.Cut, jet N.R (M.sg b.1 * h b.1) (α b) (β b)

theorem Z_eq (hR : N.Rᵀ = -N.R) (h : B → ℝ) : N.Z h = ∑ α, ∑ β, M.vec h α * M.ker h α β * M.vec (M.rf h) β := by
  have e1 : N.Z h = ∑ σ : M.Half, ∑ τ : M.Half, M.lhalf h (M.glue σ σ) * M.ker h (M.labs σ) (M.labs τ) * M.lhalf (M.rf h) (M.glue τ τ) := by
    unfold Net.Z; rw [← M.glue_bij.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    rw [M.term_split hR, M.mir_glue, M.lhalf_glue h σ τ σ, M.lhalf_glue (M.rf h) τ σ τ]
    have : ∏ b ∈ univ.filter (fun b => M.side b = 0), jet N.R (M.sg b * h b) (M.lab b (M.glue σ τ)) (M.lab b (M.glue τ σ))
        = M.ker h (M.labs σ) (M.labs τ) := by
      unfold ker labs
      rw [prod_subtype (univ.filter fun b => M.side b = 0) (p := fun b => M.side b = 0) (by simp)]
      exact prod_congr rfl fun b _ => by rw [M.lab_glue b.2 σ τ σ, M.lab_glue b.2 τ σ τ]
    rw [this]; ring
  rw [e1]; unfold vec
  simp only [sum_mul, mul_sum]
  symm
  calc _ = ∑ α, ∑ β, ∑ τ : M.Half, ∑ σ : M.Half, (if M.labs σ = α then (if M.labs τ = β then
          M.lhalf h (M.glue σ σ) * M.ker h α β * M.lhalf (M.rf h) (M.glue τ τ) else 0) else 0) := by
        refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => ?_
        split_ifs <;> simp
    _ = ∑ τ : M.Half, ∑ σ : M.Half, ∑ α, ∑ β, (if M.labs σ = α then (if M.labs τ = β then
          M.lhalf h (M.glue σ σ) * M.ker h α β * M.lhalf (M.rf h) (M.glue τ τ) else 0) else 0) := by
        rw [sum_congr rfl fun α _ => sum_comm, sum_comm]
        refine sum_congr rfl fun τ _ => ?_
        rw [sum_congr rfl fun α _ => sum_comm, sum_comm]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
        rw [sum_eq_single (M.labs σ) (fun α _ h => by simp [Ne.symm h]) (by simp)]
        simp

theorem ker_orth (hR : N.Rᵀ = -N.R) (h : B → ℝ) : (M.ker h)ᵀ * M.ker h = 1 := by
  ext1 α β
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, ker, ← prod_mul_distrib]
  have := Finset.prod_univ_sum (fun _ : M.Cut => (univ : Finset W))
    (fun b k => jet N.R (M.sg b.1 * h b.1) k (α b) * jet N.R (M.sg b.1 * h b.1) k (β b))
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp only [jet_orth hR]
  rw [Finset.prod_ite_zero]; simp [funext_iff]

theorem ker0 (h : B → ℝ) (α β : M.Cut → W) : (M.ker h α β).c0 = if α = β then 1 else 0 := by
  unfold ker; rw [Jet.prod0]; simp only [jet]; rw [Finset.prod_ite_zero]; simp [funext_iff]

theorem lhalf_congr {h h' : B → ℝ} (e : ∀ b, M.side b = -1 → h b = h' b) (ω : V → Ω) : M.lhalf h ω = M.lhalf h' ω := by
  unfold lhalf; congr 1; exact prod_congr rfl fun b hb => by rw [e b (mem_filter.1 hb).2]

theorem vec_congr {h h' : B → ℝ} (e : ∀ b, M.side b = -1 → h b = h' b) : M.vec h = M.vec h' := by
  funext α; unfold vec; exact sum_congr rfl fun σ _ => by rw [M.lhalf_congr e]

theorem vec0 (h h' : B → ℝ) (α : M.Cut → W) : (M.vec h α).c0 = (M.vec h' α).c0 := by
  unfold vec; rw [Jet.sum0, Jet.sum0]; refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · unfold lhalf; rw [Jet.mul0, Jet.mul0, Jet.prod0, Jet.prod0]; rfl
  · rfl

theorem Z_sq (hR : N.Rᵀ = -N.R) {h : B → ℝ} {g : B → ℝ} (h0 : ∀ b, M.side b = 0 → h b = 0) (h1 : ∀ b, M.side b = -1 → h b = g b)
    (h2 : ∀ b, M.side b = -1 → M.rf h b = g b) : N.Z h = ∑ α, M.vec g α * M.vec g α := by
  rw [M.Z_eq hR, M.vec_congr h1, M.vec_congr h2]
  refine sum_congr rfl fun α _ => ?_
  have hz : ∀ b : M.Cut, h b.1 = 0 := fun b => h0 b.1 b.2
  have : ∀ β, M.ker h α β = if α = β then 1 else 0 := fun β => by
    unfold ker; simp only [hz, mul_zero, jet_zero]; rw [Finset.prod_ite_zero]; simp [funext_iff]
  simp [this]

/-- **Reflection**, second order. -/
theorem step (hR : N.Rᵀ = -N.R) (h : B → ℝ) : 2 * (N.Z h).c2 ≤ (N.Z (M.hl h)).c2 + (N.Z (M.hr h)).c2 := by
  have n1 : (1 : SignType) ≠ -1 := by decide
  have n2 : (-1 : SignType) ≠ 1 := by decide
  have n3 : (0 : SignType) ≠ -1 := by decide
  have n4 : (0 : SignType) ≠ 1 := by decide
  have el : N.Z (M.hl h) = ∑ α, M.vec h α * M.vec h α := by
    refine M.Z_sq hR (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)
    · simp [GD.Reflection.hl, hb, n3, n4]
    · simp [GD.Reflection.hl, hb]
    · have : M.side (M.θ b) = 1 := by rw [M.side_θ, hb]; decide
      simp only [rf, GD.Reflection.hl, this, n1, if_false, if_true, M.s_θ, M.invol]
      rw [← mul_assoc, M.s_sq, one_mul]
  have er : N.Z (M.hr h) = ∑ α, M.vec (M.rf h) α * M.vec (M.rf h) α := by
    refine M.Z_sq hR (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)
    · simp [GD.Reflection.hr, hb, n3, n4]
    · simp [GD.Reflection.hr, hb, n2, rf]
    · have : M.side (M.θ b) = 1 := by rw [M.side_θ, hb]; decide
      simp only [rf, GD.Reflection.hr, this, if_true]
  rw [el, er, M.Z_eq hR h]
  exact Jet.two_mul_le _ _ _ (fun α => M.vec0 _ _ α) (M.ker0 h) (M.ker_orth hR h)

end Mirror

/-- The second order in full. -/
theorem Net.Z2 (N : Net V B Ω W) (h : B → ℝ) : (N.Z h).c2 = ∑ ω : V → Ω, (∏ x, N.F (ω x)) *
    (∑ b, h b ^ 2 * ((N.R * N.R) (N.p b (ω (N.tl b))) (N.q b (ω (N.hd b)))
        * ∏ k ∈ univ.erase b, if N.p k (ω (N.tl k)) = N.q k (ω (N.hd k)) then 1 else 0)
      + ∑ b, ∑ b' ∈ univ.erase b, h b * h b' * (N.R (N.p b (ω (N.tl b))) (N.q b (ω (N.hd b))) * N.R (N.p b' (ω (N.tl b'))) (N.q b' (ω (N.hd b')))
        * ∏ k ∈ (univ.erase b).erase b', if N.p k (ω (N.tl k)) = N.q k (ω (N.hd k)) then 1 else 0)) := by
  unfold Net.Z Net.term
  rw [Jet.sum2]; refine sum_congr rfl fun ω _ => ?_
  rw [Jet.mul2, Jet.con0, Jet.con1, Jet.con2, Jet.prod2]
  simp only [jet, zero_mul, mul_zero, add_zero]
  congr 1; congr 1
  · exact sum_congr rfl fun b _ => by ring
  · exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring

/-- **Second-order domination**: if every bond is cut by some mirror, the second order `Q(h) = Z(h)''` is `≤ 0` for every field `h`.
Why: `Q` is homogeneous of degree two and continuous. Suppose its maximum `m` over the unit sphere is positive, and take it at `h`. For every mirror
`|h^l|² + |h^r|² = 2 (1 - |h_cut|²)`, so `2 m = 2 Q(h) ≤ Q(h^l) + Q(h^r) ≤ m (|h^l|² + |h^r|²) = 2 m (1 - |h_cut|²)`: the field `h` vanishes on all cut bonds.
Every bond is cut by some mirror, so `h = 0`, which is not on the sphere. (`GD.max_argument_of_continuous`.) No positivity of `Z(0)` is needed. -/
theorem Net.nonpos (N : Net V B Ω W) (hR : N.Rᵀ = -N.R) {P : Type} (M : P → Mirror N) (hcov : ∀ b, ∃ i, (M i).side b = 0) (h : B → ℝ) :
    (N.Z h).c2 ≤ 0 := by
  refine GD.max_argument_of_continuous (fun h => (N.Z h).c2) ?_ ?_ (fun i => (M i).cross) (fun i => (M i).hl) (fun i => (M i).hr)
    (fun i => (M i).norm_identity) ?_ (fun b => (hcov b).imp fun i hi => by simp [GD.Reflection.cross, hi]) h
  · simp only [Net.Z2]; fun_prop
  · intro c h; simp only [Net.Z2, Pi.smul_apply, smul_eq_mul]
    rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_
    rw [mul_left_comm, mul_add (c ^ 2), mul_sum, mul_sum]
    congr 1; congr 1
    · exact sum_congr rfl fun b _ => by ring
    · exact sum_congr rfl fun b _ => by rw [mul_sum]; exact sum_congr rfl fun b' _ => by ring
  · intro i h; have := (M i).step hR h; linarith

end Heat
