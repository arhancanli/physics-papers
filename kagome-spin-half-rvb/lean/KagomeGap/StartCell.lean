import KagomeGap.StartGeo
import KagomeGap.StartRes
/-! **`StartC (RatRaw r)` without premises**, for the line `K'` with `l = 1`, width 1: the ratios `r_i(x)` of a place are ratios of raw functionals of the start cell of radius `Q`, `Q + 1 ≤ dep`, `N ≥ Q + 5` rows.
Region `C` = the preimage of the start cell under the symmetry of `place_sym`; `cut_region` (the region), `Sym.cutR` (the symmetry), `line_iff` (the cut steps). -/
namespace KagomeGap.Join
open KagomeFront Finset Kagome
theorem nb_near (s : Site) (b b' : Bool) : hexa 1 ((nb s b).x - (nb s b').x, (nb s b).y - (nb s b').y) := by
  obtain ⟨x, y, d⟩ := s
  fin_cases d <;> cases b <;> cases b' <;> simp [nb, hexa]
theorem nb_row (s : Site) (b : Bool) : (nb s b).y ≤ s.y := by
  obtain ⟨x, y, d⟩ := s
  fin_cases d <;> cases b <;> simp [nb]
theorem deg_two {B : Finset Tri} {s : Site} (h : deg B s = 2) (b : Bool) : nb s b ∈ B := by
  rw [deg_eq] at h
  by_contra n
  cases b <;> rw [if_neg n] at h <;> split_ifs at h <;> omega
theorem two_deg {B : Finset Tri} {s : Site} (h : ∀ b, nb s b ∈ B) : deg B s = 2 := by rw [deg_eq, if_pos (h _), if_pos (h _)]
theorem ofT_inj : Function.Injective ofT := fun a b h => by
  obtain ⟨x, y, u⟩ := a; obtain ⟨x', y', u'⟩ := b
  simp only [ofT, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl
theorem hexa_add {R R' a b a' b' : ℤ} (h : hexa R (a, b)) (h' : hexa R' (a' - a, b' - b)) : hexa (R + R') (a', b') := by
  unfold hexa at *; simp only at *; omega
theorem hexa_mono {R R' : ℤ} {v : ℤ × ℤ} (h : hexa R v) (k : R ≤ R') : hexa R' v := by unfold hexa at *; omega
/-- **`StartC` for the ratios of the text** -/
theorem start_C {r : ℝ} (hr : 0 < r) : StartC (RatRaw r) depC (val 1 r) 1 := by
  intro p
  by_cases hp : 1 + 4 ≤ p.a ∧ 2 ≤ p.b ∧ p.e ∈ p.K 1 ∧ (p.M 1).Nonempty
  swap
  · exact ⟨0, xs, kl, fun Q N _ _ _ ρ h => absurd h.1 hp⟩
  obtain ⟨h1, h2, h3, -⟩ := hp
  have hK : ∀ s, s ∈ p.K 1 ↔ (s ∈ sites p.B ∧ deg p.B s = 2 ∧ OnLine 1 (p.i + (p.a - 1) / 2) p.j (trS p.mir s)) := fun s => mem_filter
  have hMM : ∀ s, s ∈ p.M 1 ↔ s ∈ p.K 1 ∧ ht (trS p.mir s) < ht (trS p.mir p.e) := fun s => mem_filter
  obtain ⟨Y, t, eY, line, dist⟩ := place_sym ((hK _).1 h3).2.2
  refine ⟨t, xs, kl, fun Q N Q0 hQ hN => ?_⟩
  have dp : ∀ q : Tri, hexa (3 * Q + 22) (q.x - p.e.x, q.y - p.e.y) → q ∈ p.B := fun q hq => by
    by_contra n
    have le : sInf {n : ℕ | ∃ t : Tri, t ∉ p.B ∧ hex (t.x - p.e.x) (t.y - p.e.y) = n} ≤ hex (q.x - p.e.x) (q.y - p.e.y) := Nat.sInf_le ⟨q, n, rfl⟩
    have h : ((hex (q.x - p.e.x) (q.y - p.e.y) : ℕ) : ℤ) ≤ 3 * Q + 22 := by unfold hex; unfold hexa at hq; simp only at hq; omega
    have d1 : 3 * (Q : ℝ) + 23 ≤ dep p := by unfold depC at hQ; linarith
    have d2 : dep p ≤ ((hex (q.x - p.e.x) (q.y - p.e.y) : ℕ) : ℝ) := by unfold dep; exact_mod_cast le
    have d3 : ((hex (q.x - p.e.x) (q.y - p.e.y) : ℕ) : ℝ) ≤ 3 * (Q : ℝ) + 22 := by exact_mod_cast h
    linarith
  obtain ⟨T₀, hT⟩ : ∃ T₀ : Finset Tri, ∀ s, s ∈ T₀ ↔ ofT s ∉ outside Q := by
    have f := (region_finite Q).preimage (f := ofT) ofT_inj.injOn
    exact ⟨f.toFinset, fun s => by rw [Set.Finite.mem_toFinset]; rfl⟩
  have hexT : ∀ s, s ∈ T₀ ↔ hexa (3 * Q + 12) (s.x, s.y) := fun s => (hT s).trans not_not
  obtain ⟨C, hC⟩ : ∃ C, C = T₀.map Y.g.symm.toEmbedding := ⟨_, rfl⟩
  have mC : ∀ q, q ∈ C ↔ Y.g q ∈ T₀ := fun q => by rw [hC, mem_map_equiv, Equiv.symm_symm]
  have im : Y.im C = T₀ := by
    ext q'; obtain ⟨q, rfl⟩ := Y.g.surjective q'; rw [Y.mem_im, mC]
  have dC : ∀ q ∈ C, hexa (3 * Q + 15) (q.x - p.e.x, q.y - p.e.y) := fun q hq =>
    hexa_mono (dist (3 * Q + 12) q (by omega) ((hexT _).1 ((mC q).1 hq))) (by omega)
  have one : ∀ s ∈ sites C, ∃ b', nb s b' ∈ C := fun s hs => (mem_sites'.1 hs).elim (fun k => ⟨_, k⟩) fun k => ⟨_, k⟩
  have in2 : ∀ s ∈ sites C, ∀ b, nb s b ∈ p.B := fun s hs b => by
    obtain ⟨b', hb'⟩ := one s hs
    refine dp _ (hexa_mono (hexa_add (dC _ hb') (R' := 1) ?_) (by omega))
    have := nb_near s b b'
    rwa [show (nb s b).x - p.e.x - ((nb s b').x - p.e.x) = (nb s b).x - (nb s b').x by ring, show (nb s b).y - p.e.y - ((nb s b').y - p.e.y) = (nb s b).y - (nb s b').y by ring]
  have he : ∀ b, nb p.e b ∈ C := fun b => by
    rw [mC, ← Y.nbG, eY, hexT]
    have t3 := t.2
    generalize xor b Y.β = b'
    cases b' <;> simp only [nb, eS, hexa, if_true, if_false, Bool.false_eq_true, show ((1 : Fin 3) = 0) = False from eq_false (by decide), show ((1 : Fin 3) = 2) = False from eq_false (by decide)] <;> omega
  have hM2 : ∀ s ∈ p.M 1, s ∈ sites p.B ∧ deg p.B s = 2 := fun s hs => ⟨((hK s).1 ((hMM s).1 hs).1).1, ((hK s).1 ((hMM s).1 hs).1).2.1⟩
  rintro ρ ⟨-, x, hx, rfl⟩
  have pos : 0 < Z r p.B (p.M 1) x := Z_pos hr (inj_board (by omega) (by omega)) hx hM2
  have R1 := Y.cutR (cut_region hr in2 (fun q hq => dp q (hexa_mono (dC q hq) (by omega))) (fun s hs => deg_two (hM2 s hs).2) he x pos)
  rw [im, eY] at R1
  obtain ⟨n, x', p1, e1⟩ := R1
  refine ⟨⟨T₀, hT, Y.imS ((p.M 1).filter fun s => s ∈ sites C), fun s' => ?_, n, x'⟩, p1, e1⟩
  obtain ⟨s, rfl⟩ := Y.G.surjective s'
  rw [Y.mem_imS, mem_filter, ← im, Y.mem_sites, and_comm]
  refine and_congr_right fun hs => ?_
  have yb : -(3 * Q + 12) ≤ (Y.G s).y := by
    obtain ⟨b', hb'⟩ := one s hs
    have a := (hexT _).1 ((mC _).1 hb')
    rw [← Y.nbG] at a
    exact a.2.2.2.2.2.trans (nb_row _ _)
  refine Iff.trans ?_ (line_iff hN t _ yb).symm
  rw [← line s, hMM, hK]
  exact ⟨fun q => ⟨q.1.2.2, q.2⟩, fun q => ⟨⟨sites_mono (fun q hq => dp q (hexa_mono (dC q hq) (by omega))) hs, two_deg (in2 s hs), q.1⟩, q.2⟩⟩
#print axioms start_C
end KagomeGap.Join
