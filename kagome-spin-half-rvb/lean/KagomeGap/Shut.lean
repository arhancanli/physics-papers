import KagomeGap.Join

/-! **The field `shut` for the concrete ratios**: if nothing lost can be reached from `e₀`, the form is a product and the ratio is one number (Section 5.2 of the paper). -/

namespace KagomeGap.Kagome
open Finset

/-- all legs of `I` are cut: the form of `I` is one number, for `e` cut or not -/
theorem closed_form {B I : Finset Tri} (hI : I ⊆ B) {M : Finset Site} (hleg : ∀ s ∈ legs I, s ∈ M) {e : Site} (he : ∀ b, nb e b ∈ I) {r : ℝ} (hr : 0 ≤ r)
    {ι : Type*} [Fintype ι] (L : ι → Label) (hL : ∀ i s, s ∈ M ∨ s ∉ legs B → L i s = none) (x : ι → ℂ) :
    ∃ A, Zg r B M L x = A * ZT r I M (fun μ => if μ = fun _ => none then 1 else 0) ∧ Zg r B (insert e M) L x = A * ZT r I (insert e M) (fun μ => if μ = fun _ => none then 1 else 0) := by
  obtain ⟨C, hB, d⟩ : ∃ C, C ∪ I = B ∧ Disjoint C I := ⟨B \ I, sdiff_union_of_subset hI, sdiff_disjoint⟩
  subst hB
  obtain ⟨w, y, -, y1, -, lo⟩ := loc d M L hL hr x
  have z : ∀ k μ, μ ≠ (fun _ => none) → y k μ = 0 := fun k μ n => by
    by_contra q
    exact n (funext fun s => y1 k μ q s (hleg s.1 s.2))
  have one : ∀ k M', ZT r I M' (y k) = ‖y k fun _ => none‖ ^ 2 * ZT r I M' (fun μ => if μ = fun _ => none then 1 else 0) := fun k M' => by
    unfold ZT; rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have a : ∀ f : All I → ℂ, ∑ μ, y k μ * f μ = (y k fun _ => none) * f fun _ => none := fun f =>
      Finset.sum_eq_single _ (fun μ _ n => by rw [z k μ n, zero_mul]) fun n => absurd (mem_univ _) n
    have b : ∀ f : All I → ℂ, ∑ μ, (if μ = (fun _ => none) then (1 : ℂ) else 0) * f μ = f fun _ => none := fun f => by
      simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' univ, if_pos (mem_univ _)]
    rw [a, b]
    split_ifs
    · rw [norm_mul]; ring
    · rw [mul_zero]
  have gen : ∀ N : Finset Site, (∀ s ∈ N, ∀ b, nb s b ∈ I) → Zg r (C ∪ I) (M ∪ N) L x = (∑ k, w k * ‖y k fun _ => none‖ ^ 2) * ZT r I (M ∪ N) (fun μ => if μ = fun _ => none then 1 else 0) := fun N hN => by
    rw [lo N hN, sum_mul]
    exact sum_congr rfl fun k _ => by rw [one]; ring
  have ins : M ∪ {e} = insert e M := by rw [union_comm, ← insert_eq]
  refine ⟨∑ k, w k * ‖y k fun _ => none‖ ^ 2, ?_, ?_⟩
  · have := gen ∅ fun s hs => absurd hs (notMem_empty s)
    rwa [union_empty] at this
  · have := gen {e} fun s hs => by rw [mem_singleton.1 hs]; exact he
    rwa [ins] at this
end KagomeGap.Kagome

namespace KagomeGap.Join
open KagomeFront Finset

theorem nb_sides (s : Kagome.Site) (β : Bool) : ofS s ∈ Win.sides (ofT (Kagome.nb s β)) := (sides_of _ _).2 ⟨_, Kagome.nb_side s β⟩

/-- both triangles at `e₀`, at each of its three positions, are reached from `((0,0), u₁)` above the row of `(0,0)` -/
theorem reach {K₀ : Set Win.Step} {z : Cell} (ch : z.CoreHeld K₀) (co : Comes K₀) (t : Fin 3) (β : Bool) : Cell.Inside ((0, 0), 1) z (ofT (Kagome.nb (eS t) β)) := by
  have go : ∀ {T T' : Win.Tri} (s : Win.Step), Cell.Inside ((0, 0), 1) z T → T ∈ core ∧ s ∈ Win.sides T ∧ s ∈ Win.sides T' ∧ 0 ≤ s.1.2 → Cell.Inside ((0, 0), 1) z T' :=
    fun s h ⟨h1, h2, h3, h4⟩ => .pass _ _ s h h2 (fun q => absurd (co.2 s ((ch.cuts _ h1 s h2).1 q)) (not_lt.2 h4)) h3
  have a1 : Cell.Inside ((0, 0), 1) z ((0, 0), true) := .seed _ (by decide)
  have b1 : Cell.Inside ((0, 0), 1) z ((0, 0), false) := .seed _ (by decide)
  have a2 : Cell.Inside ((0, 0), 1) z ((1, 0), false) := go ((1, 0), 2) a1 (by decide)
  have a3 : Cell.Inside ((0, 0), 1) z ((0, 1), true) := go ((0, 1), 0) a2 (by decide)
  have a4 : Cell.Inside ((0, 0), 1) z ((1, 1), false) := go ((1, 1), 2) a3 (by decide)
  have a5 : Cell.Inside ((0, 0), 1) z ((0, 2), true) := go ((0, 2), 0) a4 (by decide)
  have b2 : Cell.Inside ((0, 0), 1) z ((-1, 1), true) := go ((-1, 1), 0) b1 (by decide)
  have b3 : Cell.Inside ((0, 0), 1) z ((0, 1), false) := go ((0, 1), 2) b2 (by decide)
  have b4 : Cell.Inside ((0, 0), 1) z ((-1, 2), true) := go ((-1, 2), 0) b3 (by decide)
  have b5 : Cell.Inside ((0, 0), 1) z ((0, 2), false) := go ((0, 2), 2) b4 (by decide)
  fin_cases t <;> cases β
  · exact b1
  · exact a1
  · exact b3
  · exact a3
  · exact b5
  · exact a5

/-- **`shut` for the concrete ratios** -/
theorem shut_core {r : ℝ} (hr : 0 < r) : ShutC (RatZ r) := by
  classical
  rintro t K₀ z ch co cl a ⟨F, pos, rfl⟩ b ⟨G, pos', rfl⟩
  obtain ⟨B, hB, M, hM, n, x⟩ := F
  obtain ⟨B', hB', M', hM', n', x'⟩ := G
  obtain rfl : B = B' := by ext s; rw [hB, hB']
  obtain rfl : M = M' := by ext s; rw [hM, hM']
  obtain ⟨I, hI⟩ : ∃ I, I = B.filter fun s => Cell.Inside ((0, 0), 1) z (ofT s) := ⟨_, rfl⟩
  have mI : ∀ {s}, s ∈ I ↔ Cell.Inside ((0, 0), 1) z (ofT s) := fun {s} => by
    rw [hI, mem_filter]; exact ⟨fun q => q.2, fun q => ⟨(hB s).2 (cl _ q), q⟩⟩
  have IB : I ⊆ B := by rw [hI]; exact filter_subset _ _
  have hleg : ∀ s ∈ Kagome.legs I, s ∈ M := fun s hs => by
    have hs' := (mem_filter.1 hs).1
    by_contra k
    have k' : ofS s ∉ z.M := fun q => k ((hM s).2 ⟨Kagome.sites_mono IB hs', Or.inl q⟩)
    have all : ∀ β β', Kagome.nb s β ∈ I → Kagome.nb s β' ∈ I := fun β β' q =>
      mI.2 (.pass _ _ (ofS s) (mI.1 q) (nb_sides s β) k' (nb_sides s β'))
    refine Kagome.not_leg (fun b => ?_) hs
    rcases Kagome.mem_sites'.1 hs' with q | q
    · exact all _ b q
    · exact all _ b q
  have he : ∀ b, Kagome.nb (eS t) b ∈ I := fun b => mI.2 (reach ch co t b)
  have hL : ∀ (μ : Kagome.All B) s, s ∈ M ∨ s ∉ Kagome.legs B → (if s ∈ M then none else Kagome.ex μ s) = none := fun μ s q => by
    by_cases k : s ∈ M
    · exact if_pos k
    · rw [if_neg k]; exact Kagome.put_out (q.resolve_left k)
  obtain ⟨P, hP⟩ : ∃ P, P = Kagome.ZT r I M (fun μ => if μ = fun _ => none then 1 else 0) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = Kagome.ZT r I (insert (eS t) M) (fun μ => if μ = fun _ => none then 1 else 0) := ⟨_, rfl⟩
  have val : ∀ (n : ℕ) (x : Fin n → Kagome.All B → ℂ), ∃ A : ℝ, (Fun.mk (t := t) (z := z) B hB M hM n x).val r M = A * P ∧
      (Fun.mk (t := t) (z := z) B hB M hM n x).val r (insert (eS t) M) = A * P' := fun n x => by
    choose A h1 h2 using fun k => Kagome.closed_form IB hleg he hr.le (fun (μ : Kagome.All B) s => if s ∈ M then none else Kagome.ex μ s) hL (x k)
    refine ⟨∑ k, A k, ?_, ?_⟩
    · rw [hP, sum_mul]; exact sum_congr rfl fun k _ => h1 k
    · rw [hP', sum_mul]; exact sum_congr rfl fun k _ => h2 k
  obtain ⟨A, h1, h2⟩ := val n x
  obtain ⟨A', h1', h2'⟩ := val n' x'
  dsimp only at pos pos' ⊢
  rw [h1] at pos ⊢
  rw [h1'] at pos' ⊢
  rw [h2, h2', mul_div_mul_left _ _ (left_ne_zero_of_mul pos.ne'), mul_div_mul_left _ _ (left_ne_zero_of_mul pos'.ne')]

/-- **THE JOIN with `osc` and `shut` proved**: what is left are `MainPart`, locality for the windows, and the place of the values -/
theorem join_two {l : ℕ} {w : ℤ} (hl : 1 ≤ l) (main : MainPart) (loc : LocalC (RatZ Kagome.rPaper))
    (start : StartC (RatZ Kagome.rPaper) depC (Kagome.val l Kagome.rPaper) w) : Kagome.GapOnParallelograms :=
  join hl main loc (shut_core (by unfold Kagome.rPaper; positivity)) start
#print axioms shut_core
#print axioms join_two
end KagomeGap.Join
