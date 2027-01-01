import KagomeGap.StartCell
import KagomeGap.Both
/-! **The premises of `LocalC` can be met together with the core**. `raw_ne`: in EVERY state with a bounded region that keeps the two triangles at `e₀`, the set `RatRaw` is not empty.
`premises_met`: region of radius 4 (24 fine steps), `K'` with 9 rows, core held, the step `(0,12) -> (1,12)` with each of the seven windows and one window of two nodes: all premises of `LocalC` hold at once, for all three positions of `e₀`. -/
namespace KagomeGap.Kagome
open Finset
/-- a board with a leg has a label of the right parity -/
theorem lab_ex {B : Finset Tri} {s₀ : Site} (h : s₀ ∈ legs B) : Nonempty (Lab B) := by
  have hs := (mem_filter.1 h).1
  by_cases p : Even (sites B).card
  · refine ⟨⟨fun _ => none, ?_⟩⟩
    have : cnt B (put (legs B) (fun _ => none) fun _ => none) = (sites B).card := by
      unfold cnt
      rw [filter_true_of_mem fun s _ q => q.2 (by unfold put; split_ifs <;> rfl)]
    rwa [this]
  · refine ⟨⟨fun s => if s.1 = s₀ then some 0 else none, ?_⟩⟩
    have : cnt B (put (legs B) (fun _ => none) fun s => if s.1 = s₀ then some 0 else none) = (sites B).card - 1 := by
      unfold cnt
      rw [← card_erase_of_mem hs]
      congr 1
      ext s
      rw [mem_filter, mem_erase]
      constructor
      · rintro ⟨a, n⟩
        refine ⟨?_, a⟩
        rintro rfl
        exact n ⟨(mem_filter.1 h).2, by rw [put_in h, if_pos rfl]; exact Option.some_ne_none _⟩
      · rintro ⟨n, a⟩
        refine ⟨a, fun q => q.2 ?_⟩
        by_cases k : s ∈ legs B
        · rw [put_in k]; exact if_neg n
        · rw [put_out k]
    rw [this]
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 p
    exact ⟨k, by omega⟩
end KagomeGap.Kagome
namespace KagomeGap.Join
open KagomeFront Finset Kagome
/-- **`RatRaw` is not empty** in any state with a bounded region in which the two triangles at `e₀` are kept, whatever is cut -/
theorem raw_ne {r : ℝ} (hr : 0 < r) {t : Fin 3} {z : Cell} {Q : ℤ} (Q0 : 0 ≤ Q) (hU : outside Q ⊆ z.U) (he : ∀ b, ofT (nb (eS t) b) ∉ z.U) : (RatRaw r t z).Nonempty := by
  classical
  obtain ⟨T₀, hT⟩ : ∃ T₀ : Finset Tri, ∀ s, s ∈ T₀ ↔ ofT s ∉ z.U := by
    have f := (Set.Finite.subset (region_finite Q) (show {T | T ∉ z.U} ⊆ {T | T ∉ outside Q} from fun T h k => h (hU k))).preimage (f := ofT) ofT_inj.injOn
    exact ⟨f.toFinset, fun s => by rw [Set.Finite.mem_toFinset]; rfl⟩
  have hexT : ∀ s ∈ T₀, hexa (3 * Q + 12) (s.x, s.y) := fun s hs => not_not.1 fun k => (hT s).1 hs (hU k)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = 3 * Q + 20 := ⟨(3 * Q + 20).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Sym.tr (0, -(3 * (c : ℤ))) := ⟨_, rfl⟩
  have Yx : ∀ q, (Y.g q).x = q.x ∧ (Y.g q).y = q.y - 3 * (c : ℤ) := fun q => by rw [hY]; exact ⟨add_zero _, (sub_eq_add_neg _ _).symm⟩
  obtain ⟨C, hC⟩ : ∃ C, C = T₀.map Y.g.symm.toEmbedding := ⟨_, rfl⟩
  have mC : ∀ q, q ∈ C ↔ Y.g q ∈ T₀ := fun q => by rw [hC, mem_map_equiv, Equiv.symm_symm]
  have im : Y.im C = T₀ := by
    ext q'; obtain ⟨q, rfl⟩ := Y.g.surjective q'; rw [Y.mem_im, mC]
  have inB : ∀ q : Tri, hexa (3 * Q + 13) (q.x, q.y - 3 * (c : ℤ)) → q ∈ board false 0 (2 * c) 0 (2 * c) := fun q hq => by
    rw [mem_board]
    obtain ⟨x, y, u⟩ := q
    unfold hexa at hq
    cases u <;> simp only [Kagome.trT, Kagome.col, Kagome.row, if_true, if_false, Bool.false_eq_true] at hq ⊢ <;> push_cast <;> omega
  have dC : ∀ q ∈ C, hexa (3 * Q + 12) (q.x, q.y - 3 * (c : ℤ)) := fun q hq => by
    have := hexT _ ((mC q).1 hq); rwa [(Yx q).1, (Yx q).2] at this
  have in2 : ∀ s ∈ sites C, ∀ b, nb s b ∈ board false 0 (2 * c) 0 (2 * c) := fun s hs b => by
    obtain ⟨b', hb'⟩ : ∃ b', nb s b' ∈ C := (mem_sites'.1 hs).elim (fun k => ⟨_, k⟩) fun k => ⟨_, k⟩
    refine inB _ (hexa_mono (hexa_add (dC _ hb') (R' := 1) ?_) (by omega))
    have := nb_near s b b'
    rwa [show (nb s b).y - 3 * (c : ℤ) - ((nb s b').y - 3 * (c : ℤ)) = (nb s b).y - (nb s b').y by ring]
  obtain ⟨M', hM'⟩ : ∃ M', M' = (sites C).filter fun s => ofS (Y.G s) ∈ z.M ∨ ofS (Y.G s) ∈ behind t := ⟨_, rfl⟩
  have hM : ∀ s ∈ M', ∀ b, nb s b ∈ board false 0 (2 * c) 0 (2 * c) := fun s hs => in2 s (by rw [hM'] at hs; exact (mem_filter.1 hs).1)
  have he' : ∀ b, nb (Y.G.symm (eS t)) b ∈ C := fun b => by rw [mC, ← Y.nbG, Equiv.apply_symm_apply, hT]; exact he _
  have leg : (⟨-1, 0, 1⟩ : Site) ∈ legs (board false 0 (2 * c) 0 (2 * c)) := by
    refine leg_out (b := false) (in_sites (b := true) ?_) ?_
    · have e1 : Kagome.col (Kagome.trT false (nb ⟨-1, 0, 1⟩ true)) = 0 := by decide
      have e2 : Kagome.row (Kagome.trT false (nb ⟨-1, 0, 1⟩ true)) = 0 := by decide
      rw [mem_board, e1, e2]; refine ⟨⟨by norm_num, ?_⟩, by norm_num, ?_⟩ <;> push_cast <;> omega
    · have e3 : Kagome.col (Kagome.trT false (nb ⟨-1, 0, 1⟩ false)) = -1 := by decide
      rw [mem_board, e3]; rintro ⟨⟨a, -⟩, -⟩; exact absurd a (by norm_num)
  obtain ⟨l₀⟩ := lab_ex leg
  have pos : 0 < Z r (board false 0 (2 * c) 0 (2 * c)) M' (fun _ => 1) := Z_pos hr (inj_board (by omega) (by omega)) (fun h => one_ne_zero (congrFun h l₀)) fun s hs => ⟨in_sites (hM s hs true), two_deg (hM s hs)⟩
  have R1 := Y.cutR (cut_region hr in2 (fun q hq => inB q (hexa_mono (dC q hq) (by omega))) hM he' _ pos)
  rw [im, Equiv.apply_symm_apply] at R1
  obtain ⟨n, x', p1, e1⟩ := R1
  refine ⟨_, ⟨T₀, hT, Y.imS (M'.filter fun s => s ∈ sites C), fun s' => ?_, n, x'⟩, p1, e1⟩
  obtain ⟨s, rfl⟩ := Y.G.surjective s'
  rw [Y.mem_imS, mem_filter, ← im, Y.mem_sites, hM', mem_filter]
  exact ⟨fun q => q.1, fun q => ⟨q, q.1⟩⟩
#print axioms raw_ne
/-- region of radius 4, `K'` with 9 rows, and the steps of the list `E` -/
def zE (E : List Win.Step) : Cell := ⟨outside 4, kSteps xs 9 ∪ {s | s ∈ E}⟩
theorem zE_ok {E : List Win.Step} (hE : ∀ s ∈ E, 7 ≤ s.1.2) (h0 : (((0, 12), 0) : Win.Step) ∉ E) : (zE E).CoreHeld (kSteps xs 9) ∧ OffCore ((zE E).win ((0, 12), 0)) ∧ (zE E).Free ((0, 0), 1) ((0, 12), 0) ∧
    SameWin E (zE E) ((0, 12), 0) := by
  have neg : ∀ s ∈ kSteps xs 9, s.1.2 < 0 := (comes_k kl (by norm_num)).2
  have near : ∀ T : Win.Tri, Near (0, 12) 0 T → T.1.1 ≤ 6 ∧ T.1.1 + T.1.2 ≤ 18 ∧ T.1.2 ≤ 18 ∧ -6 ≤ T.1.1 ∧ 6 ≤ T.1.1 + T.1.2 ∧ 6 ≤ T.1.2 := fun T h => by
    have := patch_small 0 (by norm_num) _ h
    dsimp only at this; omega
  have win : ∀ T ∈ (zE E).win ((0, 12), 0), T.1.1 ≤ 6 ∧ T.1.1 + T.1.2 ≤ 18 ∧ T.1.2 ≤ 18 ∧ -6 ≤ T.1.1 ∧ 6 ≤ T.1.1 + T.1.2 ∧ 6 ≤ T.1.2 := fun T h => near T (InWin.near h)
  have sd : ∀ {T : Win.Tri} {s : Win.Step}, s ∈ Win.sides T → (s.1.1 = T.1.1 ∧ s.1.2 = T.1.2) ∨ (s.1.1 = T.1.1 + 1 ∧ s.1.2 = T.1.2) ∨ (s.1.1 = T.1.1 - 1 ∧ s.1.2 = T.1.2 + 1) := fun {T s} h => by
    rcases sides_at h with h | h | h
    · exact Or.inl ⟨by rw [h], by rw [h]⟩
    · exact Or.inr (Or.inl ⟨by rw [h], by rw [h]⟩)
    · exact Or.inr (Or.inr ⟨by rw [h], by rw [h]⟩)
  refine ⟨⟨fun T hT k => k ?_, fun T hT s hs => ⟨fun k => k.resolve_right fun q => ?_, Or.inl⟩⟩, fun T hT w => ?_, ⟨⟨fun T w k => k ?_, fun T w T' k s hs hs' => absurd ?_ k⟩, fun k => ?_, fun T w k => ?_⟩, fun s hs => Or.inr hs, fun T T' s _ _ _ hs' hn hm => hm.resolve_left fun k => ?_⟩
  · have := core_small T hT; unfold hexa; omega
  · have a := core_small T hT; have b := hE s q; have c := sd hs; omega
  · have a := core_small T hT; have b := win T w; omega
  · have b := win T w; unfold hexa; omega
  · change hexa (3 * 4 + 12) T'.1
    have b := win T w; have c := sd hs; have d := sd hs'; unfold hexa; omega
  · rcases k with k | k
    · have := neg _ k; change (12 : ℤ) < 0 at this; omega
    · exact h0 k
  · have b := win T w; have c := sd k; dsimp only at c; omega
  · have a := neg s k; have b := near T' hn; have c := sd hs'; omega
/-- **all premises of `LocalC` at once**, with the core: the seven windows (`k`), a window of two nodes, the three positions `t`; explicit numbers -/
theorem premises_met {r : ℝ} (hr : 0 < r) : Comes (kSteps xs 9) ∧
    (∀ k < 7, ∀ t, (zE (std k false (0, 12) 0)).CoreHeld (kSteps xs 9) ∧ OffCore ((zE (std k false (0, 12) 0)).win ((0, 12), 0)) ∧ (zE (std k false (0, 12) 0)).Free ((0, 0), 1) ((0, 12), 0) ∧
      LooksW k (zE (std k false (0, 12) 0)) ((0, 12), 0) ∧ (RatRaw r t (zE (std k false (0, 12) 0))).Nonempty) ∧
    ∀ t, (zE (wide [2] [1] 1 (0, 12) 0)).CoreHeld (kSteps xs 9) ∧ OffCore ((zE (wide [2] [1] 1 (0, 12) 0)).win ((0, 12), 0)) ∧ (zE (wide [2] [1] 1 (0, 12) 0)).Free ((0, 0), 1) ((0, 12), 0) ∧
      LooksWideW [2] [1] 1 (zE (wide [2] [1] 1 (0, 12) 0)) ((0, 12), 0) ∧ (RatRaw r t (zE (wide [2] [1] 1 (0, 12) 0))).Nonempty := by
  have ne : ∀ (E : List Win.Step) (t : Fin 3), (RatRaw r t (zE E)).Nonempty := fun E t => raw_ne hr (Q := 4) (by norm_num) (fun T h => h) fun b k => k (by
    have t3 := t.2
    obtain ⟨⟨t, _⟩⟩ : Nonempty {u : ℤ // u = t.1} := ⟨⟨_, rfl⟩⟩
    cases b <;> simp only [ofT, nb, eS, hexa, if_true, if_false, Bool.false_eq_true, show ((1 : Fin 3) = 0) = False from eq_false (by decide), show ((1 : Fin 3) = 2) = False from eq_false (by decide)] <;> omega)
  refine ⟨comes_k kl (by norm_num), fun k hk t => ?_, fun t => ?_⟩
  · have a : ∀ k < 7, (∀ s ∈ std k false (0, 12) 0, 7 ≤ s.1.2) ∧ (((0, 12), 0) : Win.Step) ∉ std k false (0, 12) 0 := by decide +kernel
    obtain ⟨h1, h2, h3, h4⟩ := zE_ok (a k hk).1 (a k hk).2
    exact ⟨h1, h2, h3, ⟨hk, false, h4⟩, ne _ t⟩
  · have a : (∀ s ∈ wide [2] [1] 1 (0, 12) 0, 7 ≤ s.1.2) ∧ (((0, 12), 0) : Win.Step) ∉ wide [2] [1] 1 (0, 12) 0 := by decide +kernel
    obtain ⟨h1, h2, h3, h4⟩ := zE_ok a.1 a.2
    exact ⟨h1, h2, h3, ⟨by unfold WideOK; decide, h4⟩, ne _ t⟩
#print axioms premises_met
end KagomeGap.Join
