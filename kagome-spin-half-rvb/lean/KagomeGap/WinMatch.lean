import KagomeGap.WinMatchA
import KagomeGap.WinLocal

/-! **`LocalC` for `RatRaw`**: the window of a try is the image of the window of the certificate under the map of its place, direction and mirror image.
`local_raw`: the two parts of `LocalC (RatRaw r)` with the two premises (H3) `w.2 < 6` and (H4) `z.CoreHeld K₀`. -/

namespace KagomeGap.Geo
open KagomeFront KagomeFront.Win
variable {p : ℤ × ℤ} {d : ℕ} {mir : Bool}

section
variable {C C' : List Step} (hC : ∀ s, s ∈ C.map (GS p d mir) ↔ s ∈ C') (lt : ∀ c ∈ C, c.2 < 3)
include hC lt
theorem mem_C (hd : d < 6) {s : Step} (h : s.2 < 3) : GS p d mir s ∈ C' ↔ s ∈ C := by
  rw [← hC, List.mem_map]
  exact ⟨fun ⟨c, hc, e⟩ => by rw [← GS_inj hd (lt c hc) h e]; exact hc, fun h => ⟨s, h, rfl⟩⟩
theorem win_g (hd : d < 6) {T : Tri} (h : InWin {s | s ∈ C} (0, 0) 0 T) : InWin {s | s ∈ C'} p d (GT p d mir T) := by
  induction h with
  | seed T a b =>
    refine .seed _ (near_g hd a) ?_
    obtain ⟨k, hk⟩ := (mem_ring3 _ _).1 b
    have := side_mem (p := p) (mir := mir) hd T k
    rwa [hk, GS_stp hd (by decide), pt_zero, tn_zero hd] at this
  | pass T T' s _ a b c e ih =>
    obtain ⟨k, rfl⟩ := (mem_ring3 _ _).1 a
    obtain ⟨k', hk'⟩ := (mem_ring3 _ _).1 c
    refine .pass _ _ (GS p d mir (ring3 T k)) ih (side_mem hd T k) (fun q => b ((mem_C hC lt hd (ring3_lt T k)).1 q)) ?_ (near_g hd e)
    rw [← hk']; exact side_mem hd T' k'
theorem win_s (hd : d < 6) {T : Tri} (h : InWin {s | s ∈ C'} p d T) : ∃ T₀, InWin {s | s ∈ C} (0, 0) 0 T₀ ∧ GT p d mir T₀ = T := by
  induction h with
  | seed T a b =>
    obtain ⟨T₀, n, rfl⟩ := near_s (mir := mir) hd a
    obtain ⟨k, hk⟩ := side_sur hd T₀ b
    refine ⟨T₀, .seed _ n ((mem_ring3 _ _).2 ⟨k, GS_inj (p := p) (mir := mir) hd (ring3_lt _ _) (stp_lt (by decide) _) ?_⟩), rfl⟩
    rw [hk, GS_stp hd (by decide), pt_zero, tn_zero hd]
  | pass T T' s _ a b c e ih =>
    obtain ⟨T₀, i, rfl⟩ := ih
    obtain ⟨T₁, n, rfl⟩ := near_s (mir := mir) hd e
    obtain ⟨k, rfl⟩ := side_sur hd T₀ a
    obtain ⟨k', hk'⟩ := side_sur hd T₁ c
    refine ⟨T₁, .pass T₀ T₁ (ring3 T₀ k) i ((mem_ring3 _ _).2 ⟨k, rfl⟩) (fun q => b ((mem_C hC lt hd (ring3_lt _ _)).2 q)) ((mem_ring3 _ _).2 ⟨k', GS_inj (p := p) (mir := mir) hd (ring3_lt _ _) (ring3_lt _ _) hk'⟩) n, rfl⟩
end
end KagomeGap.Geo

namespace KagomeGap.Join
open KagomeFront Finset Geo

set_option maxHeartbeats 1600000 in
open Classical in
/-- **one window, at any place, in any direction, mirror image or not** -/
theorem local_win {K₀ : Set Win.Step} {t : Fin 3} {z : Cell} {w : Try} {mir : Bool} (hd : w.2 < 6) {C C' : List Win.Step} (hC : ∀ s, s ∈ C.map (GS w.1 w.2 mir) ↔ s ∈ C') (lt : ∀ c ∈ C, c.2 < 3)
    (ch : z.CoreHeld K₀) (o : OffCore (z.win w)) (fr : z.Free ((0, 0), 1) w) (sw : SameWin C' z w) :
    ∃ X : List Win.Tri, (X.Nodup ∧ ∀ T, T ∈ X ↔ InWin {s | s ∈ C} (0, 0) 0 T) ∧ Local (RatRaw Kagome.rPaper t) z w (form X C C) (form X C (Win.stp (0, 0) 0 :: C)) := by
  obtain ⟨X, hX⟩ : ∃ X : List Win.Tri, X.Nodup ∧ ∀ T, T ∈ X ↔ InWin {s | s ∈ C} (0, 0) 0 T :=
    ⟨(Win.patch 0).dedup.filter fun T => decide (InWin {s | s ∈ C} (0, 0) 0 T), (List.nodup_dedup _).filter _, fun T => by
      rw [List.mem_filter, List.mem_dedup, decide_eq_true_iff]; exact ⟨fun h => h.2, fun h => ⟨(near0 T).1 (near_of h), h⟩⟩⟩
  refine ⟨X, hX, ?_⟩
  obtain ⟨p, d⟩ := w
  dsimp only at hd hC
  have wn := sw.win
  dsimp only at wn
  obtain ⟨XF, hXF⟩ : ∃ XF : Finset Kagome.Tri, XF = (X.map fun T => toT (GT p d mir T)).toFinset := ⟨_, rfl⟩
  have mXF : ∀ T, T ∈ XF ↔ ∃ T₀ ∈ X, toT (GT p d mir T₀) = T := fun T => by rw [hXF, List.mem_toFinset, List.mem_map]
  have tinj : ∀ {T T' : Win.Tri}, toT T = toT T' → T = T' := fun {T T'} h => by obtain ⟨⟨x, y⟩, u⟩ := T; obtain ⟨⟨x', y'⟩, u'⟩ := T'; simpa [toT, and_assoc] using h
  choose c hc using fun i : Fin X.length => side_g (p := p) (mir := mir) hd (X.get i)
  obtain ⟨g, hg⟩ : ∃ g : Fin X.length ≃ ↥XF, ∀ i, (g i).1 = toT (GT p d mir (X.get i)) := by
    refine ⟨Equiv.ofBijective (fun i => ⟨toT (GT p d mir (X.get i)), (mXF _).2 ⟨_, X.get_mem i, rfl⟩⟩) ⟨fun i j h => ?_, fun ⟨T, hT⟩ => ?_⟩, fun _ => rfl⟩
    · exact (List.nodup_iff_injective_get.1 hX.1) (GT_inj hd (tinj (congrArg Subtype.val h)))
    · obtain ⟨T₀, h0, e⟩ := (mXF T).1 hT
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 h0
      exact ⟨i, Subtype.ext (show toT (GT p d mir (X.get i)) = T by rw [hi, e])⟩
  have l3 : ∀ h : Fin X.length × Fin 3, (side X h).2 < 3 := fun h => ring3_lt _ _
  have Ginj : ∀ {s s' : Win.Step}, s.2 < 3 → s'.2 < 3 → toS (GS p d mir s) = toS (GS p d mir s') → s = s' := fun h1 h2 h => by
    have := congrArg ofS h
    rw [of_toS (GS_lt _), of_toS (GS_lt _)] at this
    exact GS_inj hd h1 h2 this
  let m : Kagome.Mt X XF mir := {
    g := g
    π := fun i => if mir = true then Equiv.subLeft (c i) else Equiv.addRight (c i)
    sen := fun i => ⟨c i, fun k => by cases mir <;> rfl⟩
    G := fun s => toS (GS p d mir s)
    side := fun i k => by
      rw [hg]; refine (hc i k).trans (congrArg _ ?_); cases mir <;> rfl
    inj := fun h h' e => Ginj (l3 h) (l3 h') e }
  have iw : ∀ i, InWin {s | s ∈ C'} p d (GT p d mir (X.get i)) := fun i => win_g hC lt hd ((hX.2 _).1 (X.get_mem i))
  refine local_mt (K₀ := K₀) m (s := toS (Win.stp p d)) (fun T => ?_) fr o ch (of_toS (stp_lt hd p)) (fun h h' ne e => ?_) (fun h q => ?_) fun h => ?_
  · rw [wn, mXF]
    constructor
    · rintro ⟨T₀, h0, rfl⟩; exact win_g hC lt hd ((hX.2 _).1 h0)
    · intro h
      obtain ⟨T₀, h0, e⟩ := win_s hC lt hd h
      exact ⟨T₀, (hX.2 _).2 h0, (congrArg toT e).trans (rfl : toT (ofT T) = T)⟩
  · change _ ↔ ofS (toS (GS p d mir (side X h))) ∈ z.M
    rw [of_toS (GS_lt _), ← mem_C hC lt hd (l3 h)]
    refine ⟨fun q => sw.1 _ q, fun q => ?_⟩
    have ni : X.get h'.1 ≠ X.get h.1 := fun k => by
      have i : h'.1 = h.1 := (List.nodup_iff_injective_get.1 hX.1) k
      refine ne (Prod.ext i.symm (ring3_inj (X.get h.1) ?_))
      have e' : ring3 (X.get h.1) h.2 = ring3 (X.get h'.1) h'.2 := e
      rw [e', i]
    refine sw.2 _ _ _ (iw h.1) (side_mem hd (X.get h.1) h.2) (fun k => ni (GT_inj hd k)) ?_ (near_of (iw h'.1)) q
    have := side_mem (p := p) (mir := mir) hd (X.get h'.1) h'.2
    rwa [show ring3 (X.get h'.1) h'.2 = side X h from e.symm] at this
  · change ofS (toS (GS p d mir (side X h))) ∈ z.M
    rw [of_toS (GS_lt _)]; exact sw.1 _ ((mem_C hC lt hd (l3 h)).2 q)
  · change _ ↔ toS (GS p d mir (side X h)) = toS (Win.stp p d)
    have e : GS p d mir (Win.stp (0, 0) 0) = Win.stp p d := by rw [GS_stp hd (by decide), pt_zero, tn_zero hd]
    rw [← e]
    exact ⟨fun q => by rw [q], fun q => Ginj (l3 h) (stp_lt (by decide) _) q⟩

theorem std_lt : ∀ k < 7, ∀ c ∈ std k false (0, 0) 0, c.2 < 3 := by decide +kernel

open Classical in
/-- **`LocalC (RatRaw r)` with the premises (H3), (H4)** -/
theorem local_raw (t : Fin 3) (K₀ : Set Win.Step) :
    (∀ z w k, w.2 < 6 → z.CoreHeld K₀ → OffCore (z.win w) → z.Free ((0, 0), 1) w → LooksW k z w →
      ∃ X, IsWin k X ∧ Local (RatRaw Kagome.rPaper t) z w (form X (std k false (0, 0) 0) (std k false (0, 0) 0)) (form X (std k false (0, 0) 0) (Win.stp (0, 0) 0 :: std k false (0, 0) 0))) ∧
    ∀ z w A B j, w.2 < 6 → z.CoreHeld K₀ → OffCore (z.win w) → z.Free ((0, 0), 1) w → LooksWideW A B j z w →
      ∃ X, IsWide A B j X ∧ Local (RatRaw Kagome.rPaper t) z w (form X (wide A B j (0, 0) 0) (wide A B j (0, 0) 0)) (form X (wide A B j (0, 0) 0) (Win.stp (0, 0) 0 :: wide A B j (0, 0) 0)) := by
  refine ⟨fun z w k hd ch o fr l => ?_, fun z w A B j hd ch o fr l => ?_⟩
  · obtain ⟨k7, mir, sw⟩ := l
    exact local_win hd (std_map hd k) (std_lt k k7) ch o fr sw
  · exact local_win hd (wide_map hd l.1) (wide_lt A B j) ch o fr l.2
#print axioms local_raw
end KagomeGap.Join
