import KagomeGap.CutBound

/-! **Functionals that see the END of `B`**. Text, l. 277: after a loss the spins of the open steps between `B'` and the lost part belong to the lost part, and the labels there
are those of `B'` itself. `W`: these steps. `o i`: the label of the end at `B`, `none` = the spin is not used by `B`, `some v` = `B` uses it and its value is `v`; there is NO sum over this spin, and vectors
`x` may mix these labels. `Zr` = such a form; `Zg` (Loc.lean) gives the spin to `B` and sums over it. `loc_raw`: Lemma 3.1 for `Zr` when `T` has no side in `W`; the forms of `T` are the same `ZT` as before. -/

namespace KagomeGap.Kagome
open Finset

/-- the labels `o` of the ends at the steps `W`, written over the dummies: inside `B` the end is used or not, the end outside is not used -/
def mq {B : Finset Tri} (W : Finset Site) (o : Label) (q : Ends B → Bool) : Ends B → Bool := fun e => if e.1.1 ∈ W then decide (nb e.1.1 e.2 ∈ B) && (o e.1.1).isSome else q e
def ms {B : Finset Tri} (W : Finset Site) (o : Label) (σ : Ends B → Fin 2) : Ends B → Fin 2 := fun e => if e.1.1 ∈ W then (o e.1.1).getD 0 else σ e

/-- **the form with own labels at the steps `W`** (the dummies at `W` give one constant factor) -/
noncomputable def Zr {ι : Type*} [Fintype ι] (r : ℝ) (B : Finset Tri) (M W : Finset Site) (o : ι → Label) (x : ι → ℂ) : ℝ :=
  ∑ q : Ends B → Bool, ∑ σ : Ends B → Fin 2, if Tied (M ∪ W) q σ then
    wgt r q * ‖∑ i, x i * (VM B (M ∪ W) (fun _ => none) (eL true (mq W (o i) q)) (eL 0 (ms W (o i) σ)) : ℂ)‖ ^ 2 else 0

theorem Zr_nonneg {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) (B : Finset Tri) (M W : Finset Site) (o : ι → Label) (x : ι → ℂ) : 0 ≤ Zr r B M W o x :=
  sum_nonneg fun q _ => sum_nonneg fun σ _ => by
    split_ifs
    · exact mul_nonneg (wgt_nonneg hr q) (sq_nonneg _)
    · exact le_rfl

section
variable {C T B : Finset Tri} {M M₀ M₁ N W : Finset Site}

theorem mq_ov (hW : ∀ s ∈ W, s ∉ sites T) (o : Label) (a : Ends T → Bool) (c : Ends B → Bool) : mq W o (ov true M T B a c) = ov true M T B a (mq W o c) := by
  funext e
  by_cases n : ow M T e.1.1 e.2
  · have k : e.1.1 ∉ W := fun k => hW _ k n.1
    rw [ov_in n]; unfold mq; rw [if_neg k, ov_in n]
  · rw [ov_out n]; unfold mq; rw [ov_out n]
theorem ms_ov (hW : ∀ s ∈ W, s ∉ sites T) (o : Label) (a : Ends T → Fin 2) (c : Ends B → Fin 2) : ms W o (ov 0 M T B a c) = ov 0 M T B a (ms W o c) := by
  funext e
  by_cases n : ow M T e.1.1 e.2
  · have k : e.1.1 ∉ W := fun k => hW _ k n.1
    rw [ov_in n]; unfold ms; rw [if_neg k, ov_in n]
  · rw [ov_out n]; unfold ms; rw [ov_out n]

/-- the configurations outside `T` that occur -/
def DR (C T : Finset Tri) (M₁ W : Finset Site) (c : Ends (C ∪ T) → Bool) (c' : Ends (C ∪ T) → Fin 2) : Prop :=
  (∀ s : ↥(sites (C ∪ T)), s.1 ∉ sites T → s.1 ∉ M₁ → (∀ b, c (s, b) = true) ∧ c' (s, true) = c' (s, false)) ∧
  ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ → s.1 ∉ W → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false
noncomputable instance (C T : Finset Tri) (M₁ W : Finset Site) (c : Ends (C ∪ T) → Bool) (c' : Ends (C ∪ T) → Fin 2) : Decidable (DR C T M₁ W c c') := Classical.dec _

/-- the vector that the triangles of `C` and the end vector `x` leave at the labels of `T` -/
noncomputable def yr (C T : Finset Tri) (M₁ W : Finset Site) {ι : Type*} [Fintype ι] (o : ι → Label) (x : ι → ℂ) (c : Ends (C ∪ T) → Bool) (c' : Ends (C ∪ T) → Fin 2) (μ : All T) : ℂ :=
  ∑ i, x i * yy C T M₁ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) (mq W (o i) c) (ms W (o i) c') μ

theorem amp_raw (h : Disjoint C T) (hN : ∀ s ∈ N, ∀ b, nb s b ∈ T) (hW : ∀ s ∈ W, s ∉ sites T) (WM : W ⊆ M₁) {ι : Type*} [Fintype ι] (o : ι → Label) (x : ι → ℂ)
    {a : Ends T → Bool} {a' : Ends T → Fin 2} {c : Ends (C ∪ T) → Bool} {c' : Ends (C ∪ T) → Fin 2} (t : Tied (M₁ ∪ N) a a') (D : DR C T M₁ W c c') :
    ∑ i, x i * (VM (C ∪ T) (M₁ ∪ N) (fun _ => none) (eL true (mq W (o i) (ov true (M₁ ∪ N) T (C ∪ T) a c))) (eL 0 (ms W (o i) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c'))) : ℂ) =
      ∑ μ, yr C T M₁ W o x c c' μ * (VM T (M₁ ∪ N) (ex μ) (qT T (eL true a)) (eL 0 a') : ℂ) := by
  have one : ∀ i, (VM (C ∪ T) (M₁ ∪ N) (fun _ => none) (eL true (mq W (o i) (ov true (M₁ ∪ N) T (C ∪ T) a c))) (eL 0 (ms W (o i) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c'))) : ℂ) =
      ∑ μ, yy C T M₁ (fun _ : Unit => (fun _ => none : Label)) (fun _ => 1) (mq W (o i) c) (ms W (o i) c') μ * (VM T (M₁ ∪ N) (ex μ) (qT T (eL true a)) (eL 0 a') : ℂ) := fun i => by
    have p1 : ∀ s : ↥(sites (C ∪ T)), s.1 ∉ sites T → s.1 ∉ M₁ ∪ N → (∀ b, mq W (o i) c (s, b) = true) ∧ ms W (o i) c' (s, true) = ms W (o i) c' (s, false) := fun s s1 s2 => by
      have n : s.1 ∉ M₁ := fun k => s2 (mem_union_left _ k)
      have n' : s.1 ∉ W := fun k => n (WM k)
      simp only [mq, ms, if_neg n']; exact D.1 s s1 n
    have p2 : ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ → ∀ b, nb s.1 b ∉ C ∪ T → mq W (o i) c (s, b) = false := fun s s1 b s2 => by
      by_cases k : s.1 ∈ W
      · simp only [mq, if_pos k, decide_eq_false s2, Bool.false_and]
      · simp only [mq, if_neg k]; exact D.2 s s1 k b s2
    have A := amp_loc h hN (M₀ := M₁) (fun _ : Unit => (fun _ => none : Label)) (fun _ _ _ => rfl) (fun _ => 1) t p1 p2
    rw [Fintype.sum_unique, one_mul] at A
    rw [mq_ov hW, ms_ov hW]; exact A
  simp only [one, yr, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **Lemma 3.1 (locality) for functionals that see the end of `B` at the steps `W`**: if `T` has no side in `W`, they are positive functionals of the form `ZT` of `T`, the spins of the legs of `T` summed -/
theorem loc_raw (h : Disjoint C T) (M₀ W : Finset Site) (hW : ∀ s ∈ W, s ∉ sites T) {ι : Type*} [Fintype ι] (o : ι → Label) {r : ℝ} (hr : 0 ≤ r) (x : ι → ℂ) :
    ∃ (w : (Ends (C ∪ T) → Bool) × (Ends (C ∪ T) → Fin 2) → ℝ) (y : (Ends (C ∪ T) → Bool) × (Ends (C ∪ T) → Fin 2) → All T → ℂ),
    (∀ k, 0 ≤ w k) ∧ (∀ k μ, y k μ ≠ 0 → ∀ s : ↥(legs T), s.1 ∈ M₀ ∪ W → μ s = none) ∧
    ∀ N : Finset Site, (∀ s ∈ N, ∀ b, nb s b ∈ T) → Zr r (C ∪ T) (M₀ ∪ N) W o x = ∑ k, w k * ZT r T (M₀ ∪ W ∪ N) (y k) := by
  obtain ⟨M₁, hM⟩ : ∃ M₁, M₁ = M₀ ∪ W := ⟨_, rfl⟩
  have WM : W ⊆ M₁ := by rw [hM]; exact subset_union_right
  rw [← hM]
  obtain ⟨c₁, h1⟩ : ∃ c₁ : ℝ, c₁ = Fintype.card (Ends T → Bool) := ⟨_, rfl⟩
  obtain ⟨c₂, h2⟩ : ∃ c₂ : ℝ, c₂ = Fintype.card (Ends T → Fin 2) := ⟨_, rfl⟩
  have p1 : 0 < c₁ := by rw [h1]; exact_mod_cast Fintype.card_pos
  have p2 : 0 < c₂ := by rw [h2]; exact_mod_cast Fintype.card_pos
  have sub : T ⊆ C ∪ T := subset_union_right
  refine ⟨fun k => (if DR C T M₁ W k.1 k.2 then wO r (C ∪ T) T M₁ k.1 else 0) / (c₁ * c₂), fun k => yr C T M₁ W o x k.1 k.2, fun k => ?_, fun k μ hy s hs => ?_, fun N hN => ?_⟩
  · refine div_nonneg ?_ (by positivity)
    split_ifs
    · exact prod_nonneg fun e _ => by split_ifs <;> first | exact zero_le_one | exact hr
    · exact le_rfl
  · by_contra n
    refine hy (sum_eq_zero fun i _ => mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => sum_eq_zero fun m _ => if_neg fun e => n ?_))
    rw [e]
    exact put_out fun q => (mem_sdiff.1 q).2 hs
  · have eU : M₀ ∪ N ∪ W = M₁ ∪ N := by rw [hM, union_right_comm]
    have owN : ∀ s b, ow (M₁ ∪ N) T s b ↔ ow M₁ T s b := fun s b =>
      ⟨fun o => ⟨o.1, fun k => o.2 (mem_union_left _ k)⟩, fun o => ⟨o.1, fun k => (mem_union.1 k).elim o.2 fun q => hN s q b⟩⟩
    have wN : ∀ c, wO r (C ∪ T) T (M₁ ∪ N) c = wO r (C ∪ T) T M₁ c := fun c => prod_congr rfl fun e _ => if_congr (owN _ _) rfl rfl
    obtain ⟨F, hF⟩ : ∃ F : (Ends (C ∪ T) → Bool) → (Ends (C ∪ T) → Fin 2) → ℝ, ∀ q σ, F q σ = if Tied (M₁ ∪ N) q σ then
      wgt r q * ‖∑ i, x i * (VM (C ∪ T) (M₁ ∪ N) (fun _ => none) (eL true (mq W (o i) q)) (eL 0 (ms W (o i) σ)) : ℂ)‖ ^ 2 else 0 := ⟨_, fun _ _ => rfl⟩
    have P : ∀ a a' c c', F (ov true (M₁ ∪ N) T (C ∪ T) a c) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c') = (if DR C T M₁ W c c' then wO r (C ∪ T) T M₁ c else 0) *
        (if Tied (M₁ ∪ N) a a' then wT r T (M₁ ∪ N) a * ‖∑ μ, yr C T M₁ W o x c c' μ * (VM T (M₁ ∪ N) (ex μ) (qT T (eL true a)) (eL 0 a') : ℂ)‖ ^ 2 else 0) := by
      intro a a' c c'
      rw [hF]
      by_cases t : Tied (M₁ ∪ N) (ov true (M₁ ∪ N) T (C ∪ T) a c) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c')
      · obtain ⟨t1, t2⟩ := (tied_ov sub).1 t
        have t2' : ∀ s : ↥(sites (C ∪ T)), s.1 ∉ sites T → s.1 ∉ M₁ → (∀ b, c (s, b) = true) ∧ c' (s, true) = c' (s, false) := fun s a1 a2 =>
          t2 s a1 fun k => (mem_union.1 k).elim a2 fun q => a1 (mem_sites'.2 (Or.inl (hN _ q _)))
        rw [if_pos t, if_pos t1, wgt_ov r sub, wN]
        by_cases D : ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₁ → s.1 ∉ W → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false
        · rw [if_pos (show DR C T M₁ W c c' from ⟨t2', D⟩), amp_raw h hN hW WM o x t1 ⟨t2', D⟩]; ring
        · rw [if_neg (show ¬DR C T M₁ W c c' from fun q => D q.2), zero_mul]
          push_neg at D
          obtain ⟨s, s1, s0, b, s2, s3⟩ := D
          have n : ¬ow (M₁ ∪ N) T s.1 b := fun n => s2 (mem_union_right _ (n.2 (mem_union_left _ s1)))
          have z : ∀ i, VM (C ∪ T) (M₁ ∪ N) (fun _ => none) (eL true (mq W (o i) (ov true (M₁ ∪ N) T (C ∪ T) a c))) (eL 0 (ms W (o i) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c'))) = 0 := fun i =>
            VM_zero s.2 (mem_union_left _ s1) s2 (by rw [mq_ov hW, eL_in true _ s.2, ov_out (e := (s, b)) n]; simp only [mq, if_neg s0]; simpa using s3)
          simp [z]
      · rw [if_neg t]
        by_cases t1 : Tied (M₁ ∪ N) a a'
        · rw [if_neg, zero_mul]
          exact fun D => t ((tied_ov sub).2 ⟨t1, fun s a1 a2 => D.1 s a1 fun k => a2 (mem_union_left _ k)⟩)
        · rw [if_neg t1, mul_zero]
    have A : ∑ c, ∑ c', (if DR C T M₁ W c c' then wO r (C ∪ T) T M₁ c else 0) * ZT r T (M₁ ∪ N) (yr C T M₁ W o x c c') = c₁ * c₂ * Zr r (C ∪ T) (M₀ ∪ N) W o x := by
      calc _ = ∑ c, ∑ c', ∑ a, ∑ a', F (ov true (M₁ ∪ N) T (C ∪ T) a c) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c') := by
            refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
            unfold ZT; rw [mul_sum]
            refine sum_congr rfl fun a _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun a' _ => (P a a' c c').symm
        _ = ∑ c, ∑ a, ∑ c', ∑ a', F (ov true (M₁ ∪ N) T (C ∪ T) a c) (ov 0 (M₁ ∪ N) T (C ∪ T) a' c') := sum_congr rfl fun c _ => sum_comm
        _ = ∑ c, ∑ a, c₂ * ∑ σ, F (ov true (M₁ ∪ N) T (C ∪ T) a c) σ := by
            rw [h2]; exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => avg 0 (M₁ ∪ N) sub fun σ => F (ov true (M₁ ∪ N) T (C ∪ T) a c) σ
        _ = c₂ * (c₁ * ∑ q, ∑ σ, F q σ) := by
            simp only [← mul_sum]
            rw [h1, avg true (M₁ ∪ N) sub fun q => ∑ σ, F q σ]
        _ = _ := by
            have : ∑ q, ∑ σ, F q σ = Zr r (C ∪ T) (M₀ ∪ N) W o x := by
              unfold Zr; rw [eU]; exact sum_congr rfl fun q _ => sum_congr rfl fun σ _ => hF q σ
            rw [this]; ring
    rw [Fintype.sum_prod_type]
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [A, mul_div_cancel_left₀ _ (by positivity)]
end
#print axioms loc_raw
end KagomeGap.Kagome
