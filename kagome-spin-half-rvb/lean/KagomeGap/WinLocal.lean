import KagomeGap.WinQ
import KagomeGap.LocalFun
import KagomeGap.JoinRaw

/-! **Lemma 3.1 and 3.2 of the text for one window, if its triangles are matched with the list of the certificate**: `local_mt`. Left for `LocalC`: the match (place, direction, mirror image). -/

namespace KagomeGap.Kagome
open Finset ComplexConjugate
theorem gamW (rev : Bool) : ∃ γ : ℂ, γ * γ = (((if rev = true then -1 else 1) * (1 / √2) : ℝ) : ℂ) ∧ γ * conj γ * (√2 : ℂ) = 1 ∧ γ * conj γ * (67 / 64) * (2 * (rPaper : ℂ)) = 1 := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β * β = 1 / √2 := ⟨√(1 / √2), Real.mul_self_sqrt (by positivity)⟩
  have b : (β : ℂ) * β = ((1 / √2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hβ]
  have p : (0 : ℝ) < √2 := by positivity
  have q : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have s2 : ((1 / √2 : ℝ) : ℂ) * (√2 : ℂ) = 1 := by rw [← Complex.ofReal_mul, one_div_mul_cancel p.ne', Complex.ofReal_one]
  have s6 : ((1 / √2 : ℝ) : ℂ) * (67 / 64) * (2 * (rPaper : ℂ)) = 1 := by
    have h : (1 / √2) * (67 / 64) * (2 * rPaper) = 1 := by unfold rPaper; field_simp; nlinarith
    have h' := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at h' ⊢
    linear_combination h'
  cases rev
  · refine ⟨β, by rw [b]; simp, ?_, ?_⟩ <;> rw [Complex.conj_ofReal, b]
    exacts [s2, s6]
  · have c : Complex.I * (β : ℂ) * conj (Complex.I * (β : ℂ)) = ((1 / √2 : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal, ← b]; linear_combination (-(β : ℂ) * β) * Complex.I_mul_I
    refine ⟨Complex.I * β, ?_, by rw [c, s2], by rw [c, s6]⟩
    have : Complex.I * (β : ℂ) * (Complex.I * β) = -((β : ℂ) * β) := by linear_combination ((β : ℂ) * β) * Complex.I_mul_I
    rw [this, b]; simp

theorem yr_none {C T : Finset Tri} {M₁ W : Finset Site} {ι : Type*} [Fintype ι] {o : ι → Label} {x : ι → ℂ} {c : Ends (C ∪ T) → Bool} {c' : Ends (C ∪ T) → Fin 2} {μ : All T} (hy : yr C T M₁ W o x c c' μ ≠ 0) :
    ∀ s ∈ legs T, s ∈ M₁ → ex μ s = none := fun s hs k => by
  have e : ex μ s = μ ⟨s, hs⟩ := put_in hs
  rw [e]; by_contra n
  refine hy (sum_eq_zero fun i _ => mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => sum_eq_zero fun m _ => if_neg fun e => n ?_))
  rw [e]
  exact put_out fun q => (mem_sdiff.1 q).2 k

theorem sum3 {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid R] (f : α → β → γ → R) : ∑ k, ∑ c, ∑ c', f k c c' = ∑ p : α × β × γ, f p.1 p.2.1 p.2.2 := by simp only [Fintype.sum_prod_type]
end KagomeGap.Kagome

namespace KagomeGap.Join
open KagomeFront Finset

theorem fun_add {t : Fin 3} {z : Cell} (r : ℝ) (G H : Fun t z) : ∃ K : Fun t z, ∀ N, K.raw r (K.M ∪ N) = G.raw r (G.M ∪ N) + H.raw r (H.M ∪ N) := by
  obtain ⟨B, hB, M, hM, n, x⟩ := G
  obtain ⟨B', hB', M', hM', n', x'⟩ := H
  obtain rfl : B = B' := by ext s; rw [hB, hB']
  obtain rfl : M = M' := by ext s; rw [hM, hM']
  refine ⟨⟨B, hB, M, hM, n + n', Fin.append x x'⟩, fun N => ?_⟩
  unfold Fun.raw Fun.W
  dsimp only
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
theorem fun_sum {t : Fin 3} {z : Cell} (r : ℝ) {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (G : ι → Fun t z) : ∃ K : Fun t z, ∀ N, K.raw r (K.M ∪ N) = ∑ i ∈ s, (G i).raw r ((G i).M ∪ N) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨G a, fun N => (sum_singleton _ _).symm⟩
  | cons a s h _ ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨L, hL⟩ := fun_add r (G a) K
    exact ⟨L, fun N => by rw [hL, hK, sum_cons]⟩

theorem eS_in : ∀ (t : Fin 3) (b : Bool), ofT (Kagome.nb (eS t) b) ∈ core := by decide
theorem behind_in (t : Fin 3) (s : Kagome.Site) (h : ofS s ∈ behind t) (b : Bool) : ofT (Kagome.nb s b) ∈ core := by
  have two : ofS s = ofS ⟨0, 0, 1⟩ ∨ ofS s = ofS ⟨0, 1, 1⟩ := by
    have : ofS s ∈ [(((0, 0), 1) : Win.Step), ((0, 1), 1)] := List.mem_of_mem_take h
    simpa [ofS] using this
  rcases two with q | q <;> rw [ofS_inj q] <;> cases b <;> decide
theorem ratio {κ c a b x y : ℝ} (k : 0 < κ) (c0 : 0 < c) (h1 : κ * a = c * x) (h2 : κ * b = c * y) : (0 < a ↔ 0 < x) ∧ b / a = y / x := by
  have ea : a = c / κ * x := by field_simp; linarith
  have eb : b = c / κ * y := by field_simp; linarith
  have q : 0 < c / κ := div_pos c0 k
  rw [ea, eb]
  exact ⟨mul_pos_iff_of_pos_left q, mul_div_mul_left _ _ q.ne'⟩

open Classical in
/-- **Lemma 3.1 and 3.2 for a matched window.** `a1`, `a2`: the list `C` is what is cut in the state, but for steps with one triangle in the window; `a3`: `w0` is the step that is tried -/
theorem local_mt {K₀ : Set Win.Step} {X : List Win.Tri} {XF : Finset Kagome.Tri} {rev : Bool} (m : Kagome.Mt X XF rev) {t : Fin 3} {z : Cell} {w : Try} {C : List Win.Step} {w0 : Win.Step} {s : Kagome.Site}
    (hX : ∀ T, T ∈ XF ↔ ofT T ∈ z.win w) (fr : z.Free ((0, 0), 1) w) (o : OffCore (z.win w)) (ch : z.CoreHeld K₀) (hs : ofS s = Win.stp w.1 w.2)
    (a1 : ∀ h h', h ≠ h' → side X h = side X h' → (side X h ∈ C ↔ ofS (m.G (side X h)) ∈ z.M)) (a2 : ∀ h, side X h ∈ C → ofS (m.G (side X h)) ∈ z.M)
    (a3 : ∀ h, side X h = w0 ↔ m.G (side X h) = s) : Local (RatRaw Kagome.rPaper t) z w (form X C C) (form X C (w0 :: C)) := by
  rintro ρ ⟨F, pos, rfl⟩
  have hr : 0 < Kagome.rPaper := by unfold Kagome.rPaper; positivity
  obtain ⟨r, rr⟩ : ∃ r, r = Kagome.rPaper := ⟨_, rfl⟩
  obtain ⟨γ, hγ, hc, h6⟩ := Kagome.gamW rev
  rw [← rr] at hr h6 pos ⊢
  have XB : XF ⊆ F.B := fun T hT => (F.hB T).2 (fr.tri _ ((hX T).1 hT))
  have hW := win_W F fr hX
  have exn : ∀ {s'}, s' ∈ Kagome.sites XF → ∃ b, Kagome.nb s' b ∈ XF := fun h => (Kagome.mem_sites'.1 h).elim (fun k => ⟨_, k⟩) fun k => ⟨_, k⟩
  have sM : ∀ {s'}, s' ∈ Kagome.sites XF → (s' ∈ F.M ∪ F.W ↔ ofS s' ∈ z.M) := fun {s'} h => by
    constructor
    · intro q
      rcases mem_union.1 q with q | q
      · rcases ((F.hM _).1 q).2 with q | q
        · exact q
        · obtain ⟨b, hb⟩ := exn h; exact absurd ((hX _).1 hb) (o _ (behind_in t _ q b))
      · exact absurd h (hW _ q)
    · intro q; exact mem_union_left _ ((F.hM _).2 ⟨Kagome.sites_mono XB h, Or.inl q⟩)
  have sb : ∀ b, Kagome.nb s b ∈ XF := fun b => (hX _).2 (seed_win (by rw [← hs]; exact nb_sides s b))
  have eX : eS t ∉ Kagome.sites XF := fun h => by obtain ⟨b, hb⟩ := exn h; exact o _ (eS_in t b) ((hX _).1 hb)
  have eD : ∀ b, Kagome.nb (eS t) b ∈ F.B \ XF := fun b => mem_sdiff.2 ⟨(F.hB _).2 (ch.kept _ (eS_in t b)), fun q => o _ (eS_in t b) ((hX _).1 q)⟩
  have cuP : m.Cu C C (F.M ∪ F.W) (F.M ∪ F.W) := ⟨fun _ h => h, fun h h' n e => by rw [sM (m.mem_s h)]; exact a1 h h' n e, fun h q => (sM (m.mem_s h)).2 (a2 h q), fun _ _ q => q, fun _ _ => Iff.rfl⟩
  have cuW : m.Cu C (w0 :: C) (F.M ∪ F.W ∪ {s}) (F.M ∪ F.W) := by
    refine ⟨fun _ h => List.mem_cons_of_mem _ h, fun h h' n e => ?_, fun h q => ?_, fun h u q => ?_, fun s' h => ?_⟩
    · rw [List.mem_cons, mem_union, mem_singleton, sM (m.mem_s h), a3, a1 h h' n e]; exact or_comm
    · rw [mem_union, mem_singleton, sM (m.mem_s h)]
      exact (List.mem_cons.1 q).elim (fun q => Or.inr ((a3 h).1 q)) fun q => Or.inl (a2 h q)
    · refine (List.mem_cons.1 q).resolve_left fun q => ?_
      have g := (a3 h).1 q
      have e1 := u (m.e s true (sb true)) (m.inj _ _ ((m.G_e _ _ _).trans g.symm))
      have e0 := u (m.e s false (sb false)) (m.inj _ _ ((m.G_e _ _ _).trans g.symm))
      have := congrArg (fun t : ↥XF × Fin 3 => t.1.1.up) (m.φ.symm.injective (e1.trans e0.symm))
      dsimp only at this; rw [Kagome.nb_up, Kagome.nb_up] at this; cases this
    · rw [mem_union, mem_singleton]
      exact ⟨fun q => q.resolve_right fun q => Kagome.not_leg (by rw [q]; exact sb) h, Or.inl⟩
  obtain ⟨κP, kP, HP⟩ := m.ZT_form hγ hr hc h6 cuP
  obtain ⟨κW, kW, HW⟩ := m.ZT_form hγ hr hc h6 cuW
  -- the functionals
  obtain ⟨wt, hwt⟩ : ∃ wt : Finset Kagome.Site → (Kagome.Ends (F.B \ XF ∪ XF) → Bool) → (Kagome.Ends (F.B \ XF ∪ XF) → Fin 2) → ℝ, ∀ N c c', wt N c c' =
    if Kagome.DR (F.B \ XF) XF (F.M ∪ F.W ∪ N) F.W c c' then Kagome.wO r (F.B \ XF ∪ XF) XF (F.M ∪ F.W ∪ N) c else 0 := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Finset Kagome.Site → Fin F.n → (Kagome.Ends (F.B \ XF ∪ XF) → Bool) → (Kagome.Ends (F.B \ XF ∪ XF) → Fin 2) → Kagome.All XF → ℂ, ∀ N k c c', y N k c c' =
    Kagome.yr (F.B \ XF) XF (F.M ∪ F.W ∪ N) F.W (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k) c c' := ⟨_, fun _ _ _ _ => rfl⟩
  have wt0 : ∀ N c c', 0 ≤ wt N c c' := fun N c c' => by
    rw [hwt]; split_ifs
    · exact prod_nonneg fun e _ => by split_ifs <;> first | exact zero_le_one | exact hr.le
    · exact le_rfl
  have supp : ∀ N k c c' μ, y N k c c' μ ≠ 0 → ∀ s' ∈ Kagome.legs XF, s' ∈ F.M ∪ F.W → Kagome.ex μ s' = none := fun N k c c' μ n s' h q => by
    rw [hy] at n; exact Kagome.yr_none n s' h (mem_union_left _ q)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Finset Kagome.Site → (({h // Leg X C h} → Fin 3) → ({h // Leg X C h} → Fin 3) → ℝ) →ₗ[ℝ] ℝ, ∀ N A, Φ N A = ∑ p : Fin F.n × (Kagome.Ends (F.B \ XF ∪ XF) → Bool) × (Kagome.Ends (F.B \ XF ∪ XF) → Fin 2),
      wt N p.2.1 p.2.2 * m.Fq γ r C (F.M ∪ F.W) (y N p.1 p.2.1 p.2.2) A :=
    ⟨fun N => ∑ p : Fin F.n × (Kagome.Ends (F.B \ XF ∪ XF) → Bool) × (Kagome.Ends (F.B \ XF ∪ XF) → Fin 2), wt N p.2.1 p.2.2 • m.Fq γ r C (F.M ∪ F.W) (y N p.1 p.2.1 p.2.2), fun N A => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (Fintype.card (Kagome.Ends XF → Bool) : ℝ) * Fintype.card (Kagome.Ends XF → Fin 2) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; exact mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  have val : ∀ (N N' : Finset Kagome.Site), (∀ s' ∈ N, s' ∉ Kagome.sites XF) → (∀ s' ∈ N', ∀ b, Kagome.nb s' b ∈ XF) → ∀ (C' : List Win.Step) (κ : ℝ),
      (∀ v : Kagome.All XF → ℂ, (∀ μ, v μ ≠ 0 → ∀ s' ∈ Kagome.legs XF, s' ∈ F.M ∪ F.W → Kagome.ex μ s' = none) → Kagome.ZT r XF (F.M ∪ F.W ∪ N') v = κ * m.Fq γ r C (F.M ∪ F.W) v (form X C C')) →
      κ * Φ N (form X C C') = K * F.raw r (F.M ∪ N ∪ N') := fun N N' hN hN' C' κ H => by
    have u : F.M ∪ N ∪ F.W = F.M ∪ F.W ∪ N := union_right_comm _ _ _
    have L : ∀ k, ∑ c, ∑ c', wt N c c' * Kagome.ZT r XF (F.M ∪ F.W ∪ N ∪ N') (y N k c c') = K * Kagome.Zr r F.B (F.M ∪ N ∪ N') F.W (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k) := fun k => by
      have l := Kagome.loc_raw_ex (N := N') (sdiff_disjoint : Disjoint (F.B \ XF) XF) (F.M ∪ N) F.W hW (fun μ : Kagome.All F.B => Kagome.ex μ) r (F.x k) hN'
      have zr : Kagome.Zr r (F.B \ XF ∪ XF) (F.M ∪ N ∪ N') F.W (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k) = Kagome.Zr r F.B (F.M ∪ N ∪ N') F.W (fun μ : Kagome.All F.B => Kagome.ex μ) (F.x k) := by
        rw [sdiff_union_of_subset XB]
      rw [u, zr] at l
      rw [hK, ← l]
      exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by rw [hwt, hy]
    rw [hΦ, mul_sum, Fun.raw, mul_sum, ← sum_congr rfl fun k _ => L k, Kagome.sum3]
    refine sum_congr rfl fun p _ => ?_
    have z1 := H (y N p.1 p.2.1 p.2.2) (supp N _ _ _)
    rw [← Kagome.ZT_off r (M := F.M ∪ F.W ∪ N ∪ N') (fun s' h => ?_)] at z1
    · rw [z1]; ring
    · simp only [mem_union]; exact ⟨fun q => q.elim (fun q => q.elim Or.inl fun q => absurd h (hN s' q)) Or.inr, fun q => q.elim (fun q => Or.inl (Or.inl q)) Or.inr⟩
  have HP' : ∀ v : Kagome.All XF → ℂ, (∀ μ, v μ ≠ 0 → ∀ s' ∈ Kagome.legs XF, s' ∈ F.M ∪ F.W → Kagome.ex μ s' = none) → Kagome.ZT r XF (F.M ∪ F.W ∪ ∅) v = κP * m.Fq γ r C (F.M ∪ F.W) v (form X C C) := fun v h => by
    rw [union_empty]; exact HP v h
  have n0 : ∀ s' ∈ (∅ : Finset Kagome.Site), s' ∉ Kagome.sites XF := fun _ h => absurd h (notMem_empty _)
  have n1 : ∀ s' ∈ ({eS t} : Finset Kagome.Site), s' ∉ Kagome.sites XF := fun _ h => by rw [mem_singleton.1 h]; exact eX
  have n0' : ∀ s' ∈ (∅ : Finset Kagome.Site), ∀ b, Kagome.nb s' b ∈ XF := fun _ h => absurd h (notMem_empty _)
  have n1' : ∀ s' ∈ ({s} : Finset Kagome.Site), ∀ b, Kagome.nb s' b ∈ XF := fun _ h => by rw [mem_singleton.1 h]; exact sb
  have p0 := val ∅ ∅ n0 n0' C κP HP'
  have p1 := val {eS t} ∅ n1 n0' C κP HP'
  have q0 := val ∅ {s} n0 n1' (w0 :: C) κW HW
  have q1 := val {eS t} {s} n1 n1' (w0 :: C) κW HW
  rw [union_empty, union_empty] at p0
  rw [union_empty, union_singleton] at p1
  rw [union_empty] at q0
  refine ⟨Φ ∅, Φ {eS t}, fun A hA => ?_, (ratio kP K0 p0 p1).1.2 pos, ((ratio kP K0 p0 p1).2).symm, fun h => ?_, fun σ hσ h => ?_⟩
  · obtain ⟨a, ha⟩ := Kagome.psd_sq hA
    rw [hΦ]
    refine sum_nonneg fun p _ => mul_nonneg (wt0 _ _ _) ?_
    rw [m.Fq_sq γ r C _ ha]
    exact sum_nonneg fun tt _ => sum_nonneg fun j _ => mul_nonneg (prod_nonneg fun s' _ => m.kL_nonneg hr.le C _ s' _) (sq_nonneg _)
  · obtain ⟨G, -, hG⟩ := cut_fun F fr hs r
    have g0 := hG ∅
    have g1 := hG {eS t}
    rw [union_empty, show insert s (∅ : Finset Kagome.Site) = {s} by ext; simp] at g0
    rw [union_singleton, show F.M ∪ insert s {eS t} = F.M ∪ {eS t} ∪ {s} by ext; simp only [mem_union, mem_insert, mem_singleton]; tauto] at g1
    rw [← g0] at q0; rw [← g1] at q1
    exact ⟨G, (ratio kW K0 q0 q1).1.1 h, (ratio kW K0 q0 q1).2⟩
  · obtain ⟨a, ha⟩ := Kagome.psd_sq hσ
    obtain ⟨v, hv⟩ : ∃ v : (↥(Kagome.sites XF) → Fin 3) × ({h // Leg X C h} → Fin 3) → Kagome.All XF → ℂ, ∀ i μ, v i μ = ((√(∏ s' : ↥(Kagome.sites XF), m.kL r C (F.M ∪ F.W) s' (i.1 s')) : ℝ) : ℂ) * ((a i.2 (m.xl C (F.M ∪ F.W) μ i.1) : ℂ) * Kagome.Mt.Dm γ XF (F.M ∪ F.W) μ) := ⟨_, fun _ _ => rfl⟩
    choose G _ hG using fun i => lose_fun F hX hr (v i)
    obtain ⟨H, hH⟩ := fun_sum r (univ_nonempty (α := (↥(Kagome.sites XF) → Fin 3) × ({h // Leg X C h} → Fin 3))) G
    have e : ∀ N : Finset Kagome.Site, (∀ s' ∈ N, ∀ b, Kagome.nb s' b ∈ F.B \ XF) → Φ N σ = H.raw r (H.M ∪ N) := fun N hN => by
      rw [hH, hΦ]
      have g : ∀ i, (G i).raw r ((G i).M ∪ N) = ∑ p : Fin F.n × (Kagome.Ends (F.B \ XF ∪ XF) → Bool) × (Kagome.Ends (F.B \ XF ∪ XF) → Fin 2), wt N p.2.1 p.2.2 * ‖∑ μ, v i μ * y N p.1 p.2.1 p.2.2 μ‖ ^ 2 := fun i => by
        rw [← hG i N hN, Kagome.sum3]
        exact sum_congr rfl fun p _ => by rw [hwt, hy]
      rw [sum_congr rfl fun i _ => g i, sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [m.Fq_sq γ r C _ ha, ← mul_sum, Fintype.sum_prod_type]
      refine congrArg _ (sum_congr rfl fun tt _ => sum_congr rfl fun j _ => ?_)
      have c0 : 0 ≤ ∏ s' : ↥(Kagome.sites XF), m.kL r C (F.M ∪ F.W) s' (tt s') := prod_nonneg fun s' _ => m.kL_nonneg hr.le C _ s' _
      have f : ∑ μ, v (tt, j) μ * y N p.1 p.2.1 p.2.2 μ = ((√(∏ s' : ↥(Kagome.sites XF), m.kL r C (F.M ∪ F.W) s' (tt s')) : ℝ) : ℂ) * ∑ μ, ((a j (m.xl C (F.M ∪ F.W) μ tt) : ℂ) * Kagome.Mt.Dm γ XF (F.M ∪ F.W) μ) * y N p.1 p.2.1 p.2.2 μ := by
        rw [mul_sum]; exact sum_congr rfl fun μ _ => by rw [hv]; ring
      rw [f, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt c0]
    have e0 := e ∅ fun _ h => absurd h (notMem_empty _)
    have e1 := e {eS t} fun _ h => by rw [mem_singleton.1 h]; exact eD
    rw [union_empty] at e0; rw [union_singleton] at e1
    exact ⟨H, by rw [← e0]; exact h, by rw [e0, e1]⟩
#print axioms local_mt
end KagomeGap.Join
