import KagomeGap.FrameB

/-! **Lemma 3.3 (iii) for the line `K'`: the premise `small` of `KagomeFront.plain_half_A`**, for all places at once, also at the rim of `B`. `core_bound`: the same for the core
and any functional of a state (the field `osc`, with `CoreHeld`). `val_nonempty`: every `B` has a place with a ratio, so (LT) speaks about something.
`LT_shallow`: (LT) restricted to places of bounded depth is true; so (LT) can fail only through the decay. -/

namespace KagomeGap.Kagome
open Finset

theorem tr_nb (m : Bool) (e : Site) (β : Bool) : trT m (nb e β) = nb (trS m e) (xor m β) := by
  rw [nb_tr]; cases m <;> cases β <;> rfl
theorem mem_TQ' {m : Bool} {c n : ℕ} {Q : List (ℕ × ℕ)} {e : Site} {β : Bool} : nb e β ∈ TQ m c n Q ↔ TT c n Q (trS m e) (xor m β) := by
  rw [mem_TQ, tr_nb]; exact Iff.rfl

theorem mem_line {l : ℕ} {m : Bool} {i a j b : ℕ} {s : Site} :
    s ∈ lineK l m i a j b ↔ (∀ β, InB i a j b (trS m s) β) ∧ OnLine l (i + (a - l) / 2) j (trS m s) := by
  have k : ∀ β, nb s β ∈ board m i a j b ↔ InB i a j b (trS m s) (xor m β) := fun β => by rw [mem_board, tr_nb]; exact Iff.rfl
  have all : (∀ β, InB i a j b (trS m s) β) ↔ nb s true ∈ board m i a j b ∧ nb s false ∈ board m i a j b := by
    rw [k, k, bool2 (p := fun β => InB i a j b (trS m s) β) true]
    cases m
    · exact Iff.rfl
    · exact and_comm
  rw [all]
  unfold lineK
  rw [mem_filter, mem_sites', deg_eq]
  by_cases h1 : nb s true ∈ board m i a j b <;> by_cases h2 : nb s false ∈ board m i a j b <;> simp [h1, h2]

theorem leg_of {T : Finset Tri} {s : Site} {β : Bool} (h1 : nb s β ∈ T) (h2 : nb s (!β) ∉ T) : s ∈ legs T := by
  cases β
  · have h2' : nb s true ∉ T := h2
    exact mem_filter.2 ⟨mem_sites'.2 (Or.inr h1), by rw [deg_eq, if_pos h1, if_neg h2']⟩
  · have h2' : nb s false ∉ T := h2
    exact mem_filter.2 ⟨mem_sites'.2 (Or.inl h1), by rw [deg_eq, if_pos h1, if_neg h2']⟩

theorem shape_line {l : ℕ} (hl : 1 ≤ l) {m : Bool} {i a j b : ℕ} (ha : l + 4 ≤ a) {e : Site} (he : e ∈ lineK l m i a j b)
    (hM : ((lineK l m i a j b).filter fun s => ht (trS m s) < ht (trS m e)).Nonempty) :
    ∃ c n : ℕ, ∃ Q ∈ shapes, TQ m c n Q ⊆ board m i a j b ∧ (∀ β, nb e β ∈ TQ m c n Q) ∧
      ((∃ s ∈ (lineK l m i a j b).filter fun s => ht (trS m s) < ht (trS m e), s ∈ legs (TQ m c n Q)) ∨
        ∀ s ∈ (lineK l m i a j b).filter fun s => ht (trS m s) < ht (trS m e), ∀ β, nb s β ∈ TQ m c n Q) := by
  obtain ⟨b1, o1⟩ := mem_line.1 he
  obtain ⟨s, hs⟩ := hM
  obtain ⟨s1, s2⟩ := mem_filter.1 hs
  obtain ⟨b2, o2⟩ := mem_line.1 s1
  obtain ⟨c, n, Q, hQ, A, B, D⟩ := frame hl (by omega) (by omega) b1 o1 ⟨_, b2, o2, s2⟩
  refine ⟨c, n, Q, hQ, fun t ht' => ?_, fun β => mem_TQ'.2 (B _), ?_⟩
  · obtain ⟨q, hq, h1, h2⟩ := mem_TQ.1 ht'
    have := A q hq
    rw [mem_board]; omega
  · rcases D with ⟨S, bS, oS, lt, β, g1, g2⟩ | D
    · left
      have tS := trS_trS m S
      have x1 : xor m (xor m β) = β := by cases m <;> cases β <;> rfl
      have x2 : xor m (!(xor m β)) = !β := by cases m <;> cases β <;> rfl
      refine ⟨trS m S, mem_filter.2 ⟨mem_line.2 (by rw [tS]; exact ⟨bS, oS⟩), by rw [tS]; exact lt⟩, leg_of (β := xor m β) ?_ fun k => g2 ?_⟩
      · rw [mem_TQ', tS, x1]; exact g1
      · rwa [mem_TQ', tS, x2] at k
    · right
      intro s hs β
      obtain ⟨s1, s2⟩ := mem_filter.1 hs
      obtain ⟨b2, o2⟩ := mem_line.1 s1
      exact mem_TQ'.2 (D _ b2 o2 s2 _)

theorem injC_TQ : ∃ C₀, 0 ≤ C₀ ∧ ∀ m c n, ∀ Q ∈ shapes, InjC C₀ (TQ m c n Q) := by
  choose f f0 hf using fun p : Bool × {Q // Q ∈ shapes} => injC_of_inj (inj_TQ p.1 p.2.1 p.2.2)
  refine ⟨∑ p, f p, sum_nonneg fun p _ => f0 p, fun m c n Q hQ => ?_⟩
  obtain ⟨z, hz⟩ := TQ_shift m c n Q
  rw [hz]
  refine injC_shift z fun l₀ g => ?_
  obtain ⟨a, a1, a2⟩ := hf (m, ⟨Q, hQ⟩) l₀ g
  exact ⟨a, a1, a2.trans (single_le_sum (f := f) (fun p _ => f0 p) (mem_univ _))⟩

theorem const_TQ {r : ℝ} (hr : 0 < r) (C₀ : ℝ) : ∃ H, 0 ≤ H ∧ ∀ m c n, ∀ Q ∈ shapes,
    HH r C₀ (TQ m c n Q).card (sites (TQ m c n Q)).card * (1 + 2 / r) ^ (sites (TQ m c n Q)).card ≤ H := by
  obtain ⟨F, hF⟩ : ∃ F : Bool × {Q // Q ∈ shapes} → ℝ, ∀ p, F p = HH r C₀ (TQ p.1 0 0 p.2.1).card (sites (TQ p.1 0 0 p.2.1)).card * (1 + 2 / r) ^ (sites (TQ p.1 0 0 p.2.1)).card :=
    ⟨_, fun _ => rfl⟩
  have F0 : ∀ p, 0 ≤ F p := fun p => by rw [hF]; exact mul_nonneg (HH_nonneg hr _ _ _) (by positivity)
  refine ⟨∑ p, F p, sum_nonneg fun p _ => F0 p, fun m c n Q hQ => ?_⟩
  obtain ⟨z, hz⟩ := TQ_shift m c n Q
  have cT : (TQ m c n Q).card = (TQ m 0 0 Q).card := by rw [hz]; exact card_image_of_injective _ (mv_inj z)
  have cS : (sites (TQ m c n Q)).card = (sites (TQ m 0 0 Q)).card := by
    have := Fintype.card_congr (siE z (TQ m 0 0 Q))
    rw [Fintype.card_coe, Fintype.card_coe] at this
    rw [hz]; exact this.symm
  rw [cT, cS, ← hF (m, ⟨Q, hQ⟩)]
  exact single_le_sum (f := F) (fun p _ => F0 p) (mem_univ _)

theorem Z_step' {B T : Finset Tri} (hT : T ⊆ B) {C₀ r : ℝ} (hr : 0 < r) (hC : 0 ≤ C₀) (hI : InjC C₀ T) {M : Finset Site} (hM : ∀ s ∈ M, deg B s = 2) {e : Site}
    (he : ∀ b, nb e b ∈ T) (alt : (∃ s ∈ M, s ∈ legs T) ∨ ∀ s ∈ M, ∀ b, nb s b ∈ T) (x : Lab B → ℂ) :
    Z r B (insert e M) x ≤ HH r C₀ T.card (sites T).card * (1 + 2 / r) ^ (sites T).card * Z r B M x := by
  obtain ⟨C, hB, d⟩ : ∃ C, C ∪ T = B ∧ Disjoint C T := ⟨B \ T, sdiff_union_of_subset hT, sdiff_disjoint⟩
  subst hB
  refine Z_step d hr hC hI (L := fun l : Lab (C ∪ T) => l.ext) (fun l s q => ?_) he (alt.imp id fun k => ⟨k, fun l => l.2⟩) x
  refine put_out (q.elim (fun k hs => ?_) id)
  have h1 := (mem_filter.1 hs).2
  have h2 := hM s k
  omega

/-- **every ratio `r_i(x)`, `i ≥ 2`, is at most `h₁`; one `h₁` for all places** -/
theorem val_up {l : ℕ} {r : ℝ} (hl : 1 ≤ l) (hr : 0 < r) : ∃ h₁, 0 ≤ h₁ ∧ ∀ p, ∀ ρ ∈ val l r p, ρ ≤ h₁ := by
  obtain ⟨C₀, c0, hC⟩ := injC_TQ
  obtain ⟨H, H0, hH⟩ := const_TQ hr C₀
  refine ⟨H, H0, ?_⟩
  rintro p ρ ⟨⟨h1, h2, h3, h4⟩, x, hx, rfl⟩
  obtain ⟨c, n, Q, hQ, sub, he, alt⟩ := shape_line hl h1 h3 h4
  have iB : Inj p.B := inj_board (by omega) (by omega)
  have inn : ∀ s ∈ p.M l, s ∈ sites p.B ∧ deg p.B s = 2 := fun s hs => by
    have q : s ∈ p.K l := by unfold Place.M at hs; exact (mem_filter.1 hs).1
    exact ⟨(mem_filter.1 q).1, (mem_filter.1 q).2.1⟩
  have pos : 0 < Z r p.B (p.M l) x := Z_pos hr iB hx inn
  refine (div_le_iff₀ pos).2 ((Z_step' (T := TQ p.mir c n Q) sub hr c0 (hC _ _ _ Q hQ) (fun s hs => (inn s hs).2) he alt x).trans ?_)
  exact mul_le_mul_of_nonneg_right (hH _ _ _ Q hQ) pos.le

/-- **the premise `small` of `plain_half_A`** -/
theorem val_small {l : ℕ} {r : ℝ} (hl : 1 ≤ l) (hr : 0 < r) : ∃ h, 0 ≤ h ∧ ∀ p, ∀ a ∈ val l r p, ∀ b ∈ val l r p, |a - b| ≤ h := by
  obtain ⟨h, h0, H⟩ := val_up hl hr
  refine ⟨h, h0, fun p a ha b hb => ?_⟩
  have a1 := val_lo hr p a ha
  have b1 := val_lo hr p b hb
  have a2 := H p a ha
  have b2 := H p b hb
  rw [abs_le]; constructor <;> linarith

theorem lab_board {m : Bool} {i a j b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Nonempty (Lab (board m i a j b)) := by
  have hl : trS m ⟨(i : ℤ) - j, i + 2 * j - 1, 0⟩ ∈ legs (board m i a j b) := by
    have x1 : xor m (xor m true) = true := by cases m <;> rfl
    have x2 : xor m (!(xor m true)) = false := by cases m <;> rfl
    have c1 : col (nb ⟨(i : ℤ) - j, i + 2 * j - 1, 0⟩ true) = (2 * ((i : ℤ) - j) + (i + 2 * j - 1) + 2) / 3 := rfl
    have r1 : row (nb ⟨(i : ℤ) - j, i + 2 * j - 1, 0⟩ true) = ((i : ℤ) + 2 * j - 1 - (i - j) + 1) / 3 := rfl
    have r2 : row (nb ⟨(i : ℤ) - j, i + 2 * j - 1, 0⟩ false) = ((i : ℤ) + 2 * j - 1 - 1 - (i - j + 1) + 2) / 3 := rfl
    refine leg_of (β := xor m true) ?_ fun k => ?_
    · rw [nb_tr, x1, mem_board, trT_trT, c1, r1]; omega
    · rw [nb_tr, x2, mem_board, trT_trT, r2] at k; omega
  obtain ⟨l₀, g⟩ : ∃ l₀, Good (board m i a j b) l₀ := by
    rcases one_leg hl (fun _ => some 0) (Option.some_ne_none _) with g | g <;> exact ⟨_, g⟩
  exact ⟨⟨fun s => l₀ s.1, (good_congr fun s hs => by rw [put_in hs]).2 g⟩⟩

/-- **`val` is not empty**: every `B` has a second step with a ratio -/
theorem val_nonempty {l : ℕ} (hl : 1 ≤ l) (r : ℝ) (m : Bool) {i a j b : ℕ} (ha : l + 4 ≤ a) (hb : 2 ≤ b) : ∃ e, (val l r ⟨m, i, a, j, b, e⟩).Nonempty := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = i + (a - l) / 2 := ⟨_, rfl⟩
  have k2 : trS m ⟨(c : ℤ) - j, c + 2 * j, 1⟩ ∈ lineK l m i a j b := by
    rw [mem_line, trS_trS, ← hc]
    refine ⟨fun β => ?_, on_mk 0 0 ?_ le_rfl ?_ ⟨0, by ring⟩ (Or.inl ⟨rfl, ?_, ?_⟩)⟩
    · cases β <;> geo
    all_goals (try dsimp only); omega
  have k1 : trS m ⟨(c : ℤ) - j + 1, c + 2 * j - 1, 2⟩ ∈ lineK l m i a j b := by
    rw [mem_line, trS_trS, ← hc]
    refine ⟨fun β => ?_, on_mk (9 * l - 2) (-l) ?_ ?_ ?_ ⟨-1, by ring⟩ (Or.inr ⟨rfl, ?_, ?_⟩)⟩
    · cases β <;> geo
    all_goals (try dsimp only); omega
  obtain ⟨l₀⟩ : Nonempty (Lab (board m i a j b)) := lab_board (by omega) (by omega)
  refine ⟨trS m ⟨(c : ℤ) - j, c + 2 * j, 1⟩, _, ⟨ha, hb, k2, trS m ⟨(c : ℤ) - j + 1, c + 2 * j - 1, 2⟩, mem_filter.2 ⟨k1, ?_⟩⟩, fun _ => 1, fun h => one_ne_zero (congrFun h l₀), rfl⟩
  dsimp only
  rw [trS_trS, trS_trS]; simp only [ht]; omega

/-- (LT) holds for all places of depth at most `D`; so no single `B` and no family of bounded depth can refute it -/
theorem LT_shallow {l : ℕ} {r : ℝ} (hl : 1 ≤ l) (hr : 0 < r) (D : ℝ) : ∃ C κ : ℝ, 0 < κ ∧ ∀ p : Place, dep p ≤ D → ∀ s ∈ val l r p, ∀ t ∈ val l r p,
    |Real.log s - Real.log t| ≤ C * Real.exp (-(κ * dep p)) := by
  obtain ⟨h, h0, H⟩ := val_up hl hr
  refine ⟨(|Real.log h| + |Real.log (r / 2)|) * Real.exp D, 1, one_pos, fun p hp s hs t ht => ?_⟩
  have r2 : 0 < r / 2 := by positivity
  have bd : ∀ ρ ∈ val l r p, Real.log (r / 2) ≤ Real.log ρ ∧ Real.log ρ ≤ Real.log h := fun ρ hρ =>
    ⟨Real.log_le_log r2 (val_lo hr p ρ hρ), Real.log_le_log (r2.trans_le (val_lo hr p ρ hρ)) (H p ρ hρ)⟩
  have a1 := bd s hs
  have a2 := bd t ht
  have n1 := le_abs_self (Real.log h)
  have n2 := neg_abs_le (Real.log (r / 2))
  have b1 : |Real.log s - Real.log t| ≤ |Real.log h| + |Real.log (r / 2)| := by rw [abs_le]; constructor <;> linarith
  have e1 : 1 ≤ Real.exp D * Real.exp (-(1 * dep p)) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  calc _ ≤ (|Real.log h| + |Real.log (r / 2)|) * 1 := by rw [mul_one]; exact b1
    _ ≤ (|Real.log h| + |Real.log (r / 2)|) * (Real.exp D * Real.exp (-(1 * dep p))) := mul_le_mul_of_nonneg_left e1 (by positivity)
    _ = _ := by ring

/-- **the core of CoreSet.lean in the coordinates of this folder**; its tile `(0, 1)` is the star of `(0,0)` -/
def coreF : Finset Tri := shift (1, -2) (TQ false 0 0 [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2)])
theorem inj_core : Inj coreF := by
  refine inj_shift _ (inj_cons (inj_cons (inj_cons (inj_cons (inj_one _ _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) <;> decide +kernel

/-- **the ratio is bounded when the core is not lost and the middle step of the coarse edge below is cut** (the field `osc` with `CoreHeld`): `C` is the rest of the state,
`L`, `x` any functional, `M` any cut steps, `e₀` at one of its three positions. One constant for all. -/
theorem core_bound {r : ℝ} (hr : 0 < r) : ∃ h₁, 0 ≤ h₁ ∧ ∀ (C : Finset Tri), Disjoint C coreF → ∀ (ι : Type) [Fintype ι] (L : ι → Label) (M : Finset Site),
    (∀ i s, s ∈ M ∨ s ∉ legs (C ∪ coreF) → L i s = none) → (⟨0, -2, 1⟩ ∈ M ∨ ⟨2, -2, 2⟩ ∈ M) → ∀ (t : Fin 3) (x : ι → ℂ),
    Zg r (C ∪ coreF) (insert ⟨0, (t.1 : ℤ), 1⟩ M) L x ≤ h₁ * Zg r (C ∪ coreF) M L x := by
  obtain ⟨C₀, c0, hC⟩ := injC_of_inj inj_core
  refine ⟨_, mul_nonneg (HH_nonneg hr C₀ coreF.card (sites coreF).card) (by positivity : 0 ≤ (1 + 2 / r) ^ (sites coreF).card), fun C d ι _ L M hL hM t x => ?_⟩
  refine Z_step d hr c0 hC hL (fun b => ?_) (Or.inl ?_) x
  · revert t b; decide +kernel
  · have l1 : (⟨0, -2, 1⟩ : Site) ∈ legs coreF ∧ (⟨2, -2, 2⟩ : Site) ∈ legs coreF := by decide +kernel
    rcases hM with h | h
    · exact ⟨_, h, l1.1⟩
    · exact ⟨_, h, l1.2⟩
#print axioms val_small
#print axioms val_nonempty
#print axioms LT_shallow
#print axioms core_bound
end KagomeGap.Kagome
