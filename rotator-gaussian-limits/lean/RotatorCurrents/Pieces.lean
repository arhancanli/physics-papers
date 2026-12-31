/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Visit

/-! # Proposition 4.2 (e): loops and arcs through two given vertices

A loop, or an arc that begins and ends at the unmatched vertex `u`, passes through `w` and `w'`. Remove one pair at `w` and one at `w'` from the
matching and reverse the piece that leaves `w` and the piece that arrives at `w'` (they may be the same). The divergence changes by `-2w + 2w'`,
and the image together with the choice of one free half-edge at `w` and one at `w'` determines everything. No distinction of loops and arcs is made. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E : Type*} [Fintype E]

/-- A loop, or an arc with both ends at `u`, of the matching `π` passes through `w` and `w'`. -/
def LoopThrough (pos : Half E → V) (π : Half E → Half E) (u w w' : V) : Prop :=
  ∃ h g, pos h = w ∧ pos g = w' ∧ Conn π h g ∧ ∀ k, Conn π h k → π k = k → pos k = u

/-- The matching `π` without the pairs of `b` and of `c`. -/
def unpair (π : Half E → Half E) (b c : Half E) : Half E → Half E := fun k => if k = b ∨ k = π b ∨ k = c ∨ k = π c then k else π k

variable {pos : Half E → V} {U : Set V} {a a' : E → Bool} {π π' : Half E → Half E} {s : V → ℤ} {u v w w' : V} {b c h g k : Half E}

lemma unpair_comm (π : Half E → Half E) (b c : Half E) : unpair π b c = unpair π c b := by
  funext k
  have : (k = b ∨ k = π b ∨ k = c ∨ k = π c) ↔ (k = c ∨ k = π c ∨ k = b ∨ k = π b) := by tauto
  simp only [unpair, this]

lemma unpair_mono (k : Half E) : unpair π b c k = k ∨ unpair π b c k = π k := by
  unfold unpair; split_ifs <;> simp

lemma unpair_free_iff : unpair π b c k = k ↔ (k = b ∨ k = π b ∨ k = c ∨ k = π c) ∨ π k = k := by
  unfold unpair; split_ifs with H <;> simp [H]

lemma unpair_pairing (hπ : Pairing pos a π) (b c : Half E) : Pairing pos a (unpair π b c) where
  invol k := by
    by_cases H : k = b ∨ k = π b ∨ k = c ∨ k = π c
    · have : unpair π b c k = k := unpair_free_iff.2 (Or.inl H)
      rw [this, this]
    · have h1 : unpair π b c k = π k := by simp only [unpair, H, ite_false]
      have h2 : ¬(π k = b ∨ π k = π b ∨ π k = c ∨ π k = π c) := by
        rintro (K | K | K | K)
        · exact H (Or.inr (Or.inl (by rw [← K, hπ.invol])))
        · exact H (Or.inl (by rw [← hπ.invol k, K, hπ.invol]))
        · exact H (Or.inr (Or.inr (Or.inr (by rw [← K, hπ.invol]))))
        · exact H (Or.inr (Or.inr (Or.inl (by rw [← hπ.invol k, K, hπ.invol]))))
      rw [h1]; simp only [unpair, h2, ite_false, hπ.invol]
  same k := by rcases unpair_mono (π := π) (b := b) (c := c) k with H | H <;> rw [H]; exact hπ.same k
  sign k hk := by
    rcases unpair_mono (π := π) (b := b) (c := c) k with H | H
    · exact absurd H hk
    · rw [H] at hk ⊢; exact hπ.sign k hk

/-- After the removal of the two pairs the two halves of a pair are on different pieces. -/
lemma unpair_sep (hπ : Pairing pos a π) (hbc : pos b ≠ pos c) (H : Conn π b c) (hb : π b ≠ b) : ¬Conn (unpair π b c) b (π b) := by
  intro K
  have fb : unpair π b c b = b := unpair_free_iff.2 (Or.inl (Or.inl rfl))
  have fb' : unpair π b c (π b) = π b := unpair_free_iff.2 (Or.inl (Or.inr (Or.inl rfl)))
  have key : ∀ k, unpair π b c k = k → pos k = pos c → ¬Conn (unpair π b c) b k := by
    intro k k1 k2 k3
    have := Conn.end_unique (unpair_pairing hπ b c).invol fb k1 fb' k3 K (fun h => hbc (by rw [← h, k2])) hb
    exact hbc (by rw [← k2, this, hπ.same])
  refine key c (unpair_free_iff.2 (Or.inl (by tauto))) rfl ?_
  refine H.mem_of_closed (D := {k | Conn (unpair π b c) b k}) (fun k hk => Conn.trans hk (Conn.opp k)) (fun k hk => ?_) (Conn.refl b)
  by_cases S : k = b ∨ k = π b ∨ k = c ∨ k = π c
  · rcases S with rfl | rfl | rfl | rfl
    · exact K
    · rw [hπ.invol]; exact Conn.refl b
    · exact absurd hk (key k (unpair_free_iff.2 (Or.inl (by tauto))) rfl)
    · exact absurd hk (key _ (unpair_free_iff.2 (Or.inl (by tauto))) (hπ.same _))
  · have h1 : unpair π b c k = π k := by simp only [unpair, S, ite_false]
    have := Conn.pi (π := unpair π b c) k
    rw [h1] at this
    exact Conn.trans hk this

/-- The set of half-edges that are reversed: the piece that leaves `w` through `b` and the piece that arrives at `w'` through `c`. -/
def pieces (π : Half E → Half E) (b c : Half E) : Finset (Half E) := cls (unpair π b c) b ∪ cls (unpair π b c) c

/-- **The image.** The new pair is again a matched orientation, and its divergence has changed by `-2w + 2w'`. -/
lemma pieces_image (hπ : Matching pos U a π) (hu : u ∈ U) (hw : w ∉ U) (hw' : w' ∉ U) (hww : w ≠ w') (dw : div pos a w = 0) (dw' : div pos a w' = 0)
    (pb : pos b = w) (ob : out a b = true) (pc : pos c = w') (oc : out a c = false) (H : Conn π b c)
    (HL : ∀ k, Conn π b k → π k = k → pos k = u) :
    Matching pos U (rev (pieces π b c) a) (unpair π b c)
      ∧ div pos (rev (pieces π b c) a) = div pos a - (2 : ℤ) • pt w + (2 : ℤ) • pt w' := by
  have P := unpair_pairing hπ.toPairing b c
  have hD : Closed (unpair π b c) (pieces π b c) := (closed_cls b).union (closed_cls c)
  have hbc : pos b ≠ pos c := by rwa [pb, pc]
  have fb : π b ≠ b := free_none hπ hw dw pb
  have fc : π c ≠ c := free_none hπ hw' dw' pc
  have eb : unpair π b c b = b := unpair_free_iff.2 (Or.inl (Or.inl rfl))
  have ec : unpair π b c c = c := unpair_free_iff.2 (Or.inl (by tauto))
  have eb' : unpair π b c (π b) = π b := unpair_free_iff.2 (Or.inl (by tauto))
  have ec' : unpair π b c (π c) = π c := unpair_free_iff.2 (Or.inl (by tauto))
  have wu : w ≠ u := fun h => hw (h ▸ hu)
  have wu' : w' ≠ u := fun h => hw' (h ▸ hu)
  have mb : b ∈ pieces π b c := mem_union_left _ (mem_cls.2 (Conn.refl _))
  have mc : c ∈ pieces π b c := mem_union_right _ (mem_cls.2 (Conn.refl _))
  have nb : π b ∉ pieces π b c := by
    intro K
    rcases mem_union.1 K with K | K
    · exact unpair_sep hπ.toPairing hbc H fb (mem_cls.1 K)
    · have h1 := mate_unique P ec eb' (mem_cls.1 K) (fun h => hbc (by rw [← h, hπ.same]))
      have h2 := (mate_spec P ec).2.2.2
      rw [← h1, hπ.sign b fb, ob, oc] at h2; simp at h2
  have nc : π c ∉ pieces π b c := by
    intro K
    rcases mem_union.1 K with K | K
    · have h1 := mate_unique P eb ec' (mem_cls.1 K) (fun h => hbc (by rw [← h, hπ.same]))
      have h2 := (mate_spec P eb).2.2.2
      rw [← h1, hπ.sign c fc, ob, oc] at h2; simp at h2
    · have := unpair_sep hπ.toPairing hbc.symm (H.symm hπ.invol) fc
      rw [unpair_comm] at this
      exact this (mem_cls.1 K)
  have DC : ∀ k ∈ pieces π b c, Conn π b k := by
    intro k hk
    rcases mem_union.1 hk with K | K
    · exact (mem_cls.1 K).mono unpair_mono
    · exact H.trans ((mem_cls.1 K).mono unpair_mono)
  have Df : ∀ k ∈ pieces π b c, unpair π b c k = k → k = b ∨ k = c ∨ pos k = u := by
    intro k hk hf
    rcases unpair_free_iff.1 hf with (rfl | rfl | rfl | rfl) | h1
    · exact Or.inl rfl
    · exact absurd hk nb
    · exact Or.inr (Or.inl rfl)
    · exact absurd hk nc
    · exact Or.inr (Or.inr (HL k (DC k hk) h1))
  refine ⟨⟨?_, fun k hk => ?_, ?_⟩, ?_⟩
  · refine ⟨P.invol, P.same, fun k hk => ?_⟩
    rw [out_rev hD, out_rev hD, P.sign k hk]
    have : unpair π b c k ∈ pieces π b c ↔ k ∈ pieces π b c := ⟨fun K => by have := hD.2 _ K; rwa [P.invol] at this, hD.2 k⟩
    simp only [this]; cases out a k <;> cases decide (k ∈ pieces π b c) <;> rfl
  · rcases unpair_mono (π := π) (b := b) (c := c) k with K | K
    · exact K
    · rw [K]; exact hπ.cut k hk
  · have key : ∀ k, pos k ∉ U → unpair π b c k = k → (pos k = w ∧ out (rev (pieces π b c) a) k = false) ∨
        (pos k = w' ∧ out (rev (pieces π b c) a) k = true) ∨ (pos k ≠ w ∧ pos k ≠ w' ∧ π k = k ∧ out (rev (pieces π b c) a) k = out a k) := by
      intro k k1 k2
      rcases unpair_free_iff.1 k2 with (rfl | rfl | rfl | rfl) | h1
      · left; exact ⟨pb, by rw [out_rev hD, ob]; simp [mb]⟩
      · left; exact ⟨(hπ.same _).trans pb, by rw [out_rev hD, hπ.sign b fb, ob]; simp [nb]⟩
      · right; left; exact ⟨pc, by rw [out_rev hD, oc]; simp [mc]⟩
      · right; left; exact ⟨(hπ.same _).trans pc, by rw [out_rev hD, hπ.sign c fc, oc]; simp [nc]⟩
      · have n1 : pos k ≠ w := fun K => free_none hπ hw dw K h1
        have n2 : pos k ≠ w' := fun K => free_none hπ hw' dw' K h1
        refine Or.inr (Or.inr ⟨n1, n2, h1, ?_⟩)
        have : k ∉ pieces π b c := by
          intro K
          rcases Df k K k2 with rfl | rfl | h3
          · exact n1 pb
          · exact n2 pc
          · exact k1 (h3 ▸ hu)
        rw [out_rev hD]; simp [this]
    intro h g hh hg h1 h2
    rcases key h hh h1 with ⟨x1, x2⟩ | ⟨x1, x2⟩ | ⟨x1, x2, x3, x4⟩ <;> rcases key g (hg ▸ hh) h2 with ⟨y1, y2⟩ | ⟨y1, y2⟩ | ⟨y1, y2, y3, y4⟩
    · rw [x2, y2]
    · exact absurd (x1.symm.trans (hg.symm.trans y1)) hww
    · exact absurd (hg.trans x1) y1
    · exact absurd (y1.symm.trans (hg.trans x1)) hww
    · rw [x2, y2]
    · exact absurd (hg.trans x1) y2
    · exact absurd (hg.symm.trans y1) x1
    · exact absurd (hg.symm.trans y1) x2
    · rw [x4, y4]; exact hπ.maximal h g hh hg x3 y3
  · have nbc : b ≠ c := fun h => hbc (by rw [h])
    have sb : sg a b = 1 := sg_eq_one.2 ob
    have sc : sg a c = -1 := sg_eq_neg.2 oc
    have tot := sum_closed_free P hD
    rw [← sum_filter_add_sum_filter_not _ (fun k => pos k = u), filter_filter, filter_filter] at tot
    have e1 : (pieces π b c).filter (fun k => unpair π b c k = k ∧ ¬pos k = u) = {b, c} := by
      ext k; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨k1, k2, k3⟩
        rcases Df k k1 k2 with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · exact absurd h1 k3
      · rintro (rfl | rfl)
        · exact ⟨mb, eb, by rwa [pb]⟩
        · exact ⟨mc, ec, by rwa [pc]⟩
    rw [e1, sum_pair nbc, sb, sc] at tot
    funext v
    rw [div_rev P hD]
    have : ∑ k ∈ pieces π b c with pos k = v ∧ unpair π b c k = k, sg a k = pt w v - pt w' v := by
      by_cases hv : v = u
      · subst hv
        rw [pt_ne wu.symm, pt_ne wu'.symm]
        have e2 : (pieces π b c).filter (fun k => pos k = v ∧ unpair π b c k = k) = (pieces π b c).filter (fun k => unpair π b c k = k ∧ pos k = v) := by
          ext k; simp only [mem_filter]; tauto
        rw [e2]; linarith
      · have e2 : (pieces π b c).filter (fun k => pos k = v ∧ unpair π b c k = k) = ({b, c} : Finset (Half E)).filter fun k => pos k = v := by
          rw [← e1]; ext k; simp only [mem_filter]
          constructor
          · rintro ⟨k1, k2, k3⟩; exact ⟨⟨k1, k3, fun h => hv (k2 ▸ h)⟩, k2⟩
          · rintro ⟨⟨k1, k2, _⟩, k3⟩; exact ⟨k1, k3, k2⟩
        rw [e2, sum_filter, sum_pair nbc, sb, sc, pb, pc]
        simp only [pt, eq_comm (a := v)]
        split_ifs <;> ring
    rw [this]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The removed pairs can be put back. -/
lemma unpair_inj (hπ : Pairing pos a π) (hπ' : Pairing pos a' π') (hbc : pos b ≠ pos c) (m : ∀ k, pos k = pos b ∨ pos k = pos c → π k ≠ k)
    (m' : ∀ k, pos k = pos b ∨ pos k = pos c → π' k ≠ k) (H : unpair π b c = unpair π' b c) : π = π' := by
  have h1 : π b = π' b := by
    have : unpair π' b c (π b) = π b := by rw [← H]; exact unpair_free_iff.2 (Or.inl (by tauto))
    rcases unpair_free_iff.1 this with (K | K | K | K) | K
    · exact absurd K (m b (Or.inl rfl))
    · exact K
    · exact absurd (by rw [← hπ.same, K]) hbc
    · exact absurd (by rw [← hπ.same, K, hπ'.same]) hbc
    · exact absurd K (m' _ (Or.inl (hπ.same b)))
  have h2 : π c = π' c := by
    have : unpair π' b c (π c) = π c := by rw [← H]; exact unpair_free_iff.2 (Or.inl (by tauto))
    rcases unpair_free_iff.1 this with (K | K | K | K) | K
    · exact absurd (by rw [← hπ.same c, K]) hbc.symm
    · exact absurd (by rw [← hπ.same c, K, hπ'.same]) hbc.symm
    · exact absurd K (m c (Or.inr rfl))
    · exact K
    · exact absurd K (m' _ (Or.inr (hπ.same c)))
  funext k
  by_cases S : k = b ∨ k = π b ∨ k = c ∨ k = π c
  · rcases S with rfl | rfl | rfl | rfl
    · exact h1
    · rw [hπ.invol, h1, hπ'.invol]
    · exact h2
    · rw [hπ.invol, h2, hπ'.invol]
  · have S' : ¬(k = b ∨ k = π' b ∨ k = c ∨ k = π' c) := by rwa [← h1, ← h2]
    have := congrFun H k
    simpa only [unpair, S, S', ite_false] using this

/-- The number of free half-edges at a matched vertex is the absolute value of the divergence. -/
lemma card_free (hπ : Matching pos U a π) (hv : v ∉ U) : (univ.filter fun k => pos k = v ∧ π k = k).card = (div pos a v).natAbs := by
  rw [div_eq_free hπ.toPairing]
  rcases (univ.filter fun k => pos k = v ∧ π k = k).eq_empty_or_nonempty with H | ⟨h, hh⟩
  · rw [H]; simp
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hh).2
    have : ∀ g ∈ univ.filter (fun g => pos g = v ∧ π g = g), sg a g = sg a h := by
      intro g hg
      obtain ⟨g1, g2⟩ := (mem_filter.1 hg).2
      unfold sg; rw [hπ.maximal h g (h1 ▸ hv) (g1.trans h1.symm) h2 g2]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, Int.natAbs_mul]
    rcases sg_cases a h with h3 | h3 <;> rw [h3] <;> simp

/-- **Loops and arcs, image count**: at most four configurations for each image. -/
theorem card_loops (hu : u ∈ U) (hw : w ∉ U) (hw' : w' ∉ U) (hww : w ≠ w') (sw : s w = 0) (sw' : s w' = 0) :
    ((cfg pos U s).filter fun c => LoopThrough pos c.2 u w w').card ≤ 4 * (cfg pos U (s - (2 : ℤ) • pt w + (2 : ℤ) • pt w')).card := by
  set S := (cfg pos U s).filter fun c => LoopThrough pos c.2 u w w' with hS
  have ex : ∀ x ∈ S, ∃ p : Half E × Half E, pos p.1 = w ∧ out x.1 p.1 = true ∧ pos p.2 = w' ∧ out x.1 p.2 = false ∧ Conn x.2 p.1 p.2 ∧
      ∀ k, Conn x.2 p.1 k → x.2 k = k → pos k = u := by
    rintro ⟨a, π⟩ hx
    simp only [hS, mem_filter, mem_cfg] at hx
    obtain ⟨⟨hπ, hs⟩, h, g, h1, h2, h3, h4⟩ := hx
    have fh := free_none hπ hw (by rw [hs, sw]) h1
    have fg := free_none hπ hw' (by rw [hs, sw']) h2
    obtain ⟨b, b1, b2, b3⟩ : ∃ b, pos b = w ∧ out a b = true ∧ Conn π h b := by
      cases o : out a h
      · exact ⟨π h, (hπ.same h).trans h1, by rw [hπ.sign h fh, o]; rfl, Conn.pi h⟩
      · exact ⟨h, h1, o, Conn.refl h⟩
    obtain ⟨c, c1, c2, c3⟩ : ∃ c, pos c = w' ∧ out a c = false ∧ Conn π g c := by
      cases o : out a g
      · exact ⟨g, h2, o, Conn.refl g⟩
      · exact ⟨π g, (hπ.same g).trans h2, by rw [hπ.sign g fg, o]; rfl, Conn.pi g⟩
    exact ⟨(b, c), b1, b2, c1, c2, (b3.symm hπ.invol).trans (h3.trans c3), fun k k1 k2 => h4 k (b3.trans k1) k2⟩
  rcases S.eq_empty_or_nonempty with H | ⟨x0, hx0⟩
  · rw [H]; simp
  have : Nonempty (Half E × Half E) := ⟨(ex x0 hx0).choose⟩
  choose! f hf using ex
  have cT : ((cfg pos U (s - (2 : ℤ) • pt w + (2 : ℤ) • pt w')).sigma fun x =>
      (univ.filter fun k => pos k = w ∧ x.2 k = k) ×ˢ (univ.filter fun k => pos k = w' ∧ x.2 k = k)).card
        = 4 * (cfg pos U (s - (2 : ℤ) • pt w + (2 : ℤ) • pt w')).card := by
    rw [card_sigma, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_cfg.1 hx
    rw [card_product, card_free h1 hw, card_free h1 hw', h2]
    simp [pt, sw, sw', hww, hww.symm]
  rw [← cT]
  refine card_le_card_of_injOn (fun x => ⟨(rev (pieces x.2 (f x).1 (f x).2) x.1, unpair x.2 (f x).1 (f x).2), f x⟩) (fun x hx => ?_) ?_
  · have hx := mem_coe.1 hx
    obtain ⟨p1, o1, p2, o2, c1, c2⟩ := hf x hx
    obtain ⟨hπ, hs⟩ := mem_cfg.1 (mem_filter.1 hx).1
    have := pieces_image hπ hu hw hw' hww (by rw [hs, sw]) (by rw [hs, sw']) p1 o1 p2 o2 c1 c2
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_cfg, mem_product, mem_filter, mem_univ, true_and]
    rw [hs] at this
    exact ⟨this, ⟨p1, unpair_free_iff.2 (Or.inl (by tauto))⟩, p2, unpair_free_iff.2 (Or.inl (by tauto))⟩
  · intro x hx y hy hxy
    have hx := mem_coe.1 hx
    have hy := mem_coe.1 hy
    obtain ⟨p1, o1, p2, o2, c1, c2⟩ := hf x hx
    obtain ⟨hπ, hs⟩ := mem_cfg.1 (mem_filter.1 hx).1
    obtain ⟨hπ', hs'⟩ := mem_cfg.1 (mem_filter.1 hy).1
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at hxy
    obtain ⟨⟨e1, e2⟩, e3⟩ := hxy
    rw [← e3] at e1 e2
    have e4 : x.2 = y.2 := by
      refine unpair_inj hπ.toPairing hπ'.toPairing (by rwa [p1, p2]) ?_ ?_ e2 <;> rw [p1, p2] <;> rintro k (hk | hk)
      · exact free_none hπ hw (by rw [hs, sw]) hk
      · exact free_none hπ hw' (by rw [hs, sw']) hk
      · exact free_none hπ' hw (by rw [hs', sw]) hk
      · exact free_none hπ' hw' (by rw [hs', sw']) hk
    refine Prod.ext ?_ e4
    rw [e4] at e1
    rw [← rev_rev (pieces y.2 (f x).1 (f x).2) x.1, e1, rev_rev]

variable [Fintype V]

lemma choices_two (h0 : s w = 0) {s' : V → ℤ} (h2 : (s' w).natAbs = 2) (hd : 2 ≤ deg pos w) :
    2 * choices pos s' w = (deg pos w / 2 + 1) * choices pos s w := by
  unfold choices
  rw [h0, h2]
  obtain ⟨n, hn⟩ : ∃ n, deg pos w / 2 = n + 1 := ⟨deg pos w / 2 - 1, by omega⟩
  have e1 : (deg pos w + 2) / 2 = n + 2 := by omega
  have e2 : (deg pos w - 2) / 2 = n := by omega
  rw [e1, e2, hn]
  simp only [Int.natAbs_zero, add_zero, tsub_zero, hn, Nat.descFactorial_self]
  have := Nat.factorial_mul_descFactorial (n := n + 2) (k := n) (by omega)
  rw [show n + 2 - n = 2 by omega, Nat.factorial_two] at this
  rw [this, Nat.factorial_succ]

/-- **Proposition 4.2 (e), for every multigraph.** The number of pairs (orientation with divergence `s`, matching off `U`) in which a loop, or an arc
from `u` to `u`, passes through `w` and `w'` is at most `(k_w + 1) (k_w' + 1)` times the number of orientations with divergence `s - 2w + 2w'` times
the number of matchings; `k_w` is half the degree of `w`. (The paper has the factor `1/2` in front.) -/
theorem card_loops_le (hu : u ∈ U) (hw : w ∉ U) (hw' : w' ∉ U) (hww : w ≠ w') (sw : s w = 0) (sw' : s w' = 0) :
    ((cfg pos U s).filter fun c => LoopThrough pos c.2 u w w').card
      ≤ (deg pos w / 2 + 1) * (deg pos w' / 2 + 1) * ((orient pos (s - (2 : ℤ) • pt w + (2 : ℤ) • pt w')).card * choicesOff pos U s) := by
  rcases ((cfg pos U s).filter fun c => LoopThrough pos c.2 u w w').eq_empty_or_nonempty with H | ⟨⟨a, π⟩, hx⟩
  · rw [H]; simp
  obtain ⟨h1, h, g, p1, p2, _⟩ := mem_filter.1 hx
  obtain ⟨hπ, hs⟩ := mem_cfg.1 h1
  have two : ∀ {v : V} {k : Half E}, v ∉ U → s v = 0 → pos k = v → 2 ≤ deg pos v := by
    intro v k hv sv pk
    have fk := free_none hπ hv (by rw [hs, sv]) pk
    have : ({k, π k} : Finset (Half E)) ⊆ univ.filter fun j => pos j = v := by
      intro j hj; simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [pk, hπ.same]
    have := card_le_card this
    rwa [card_pair (fun H => fk H.symm)] at this
  have d1 := two hw sw p1
  have d2 := two hw' sw' p2
  refine (card_loops hu hw hw' hww sw sw').trans (le_of_eq ?_)
  rw [card_cfg]
  have hw2 : w' ∉ insert w U := by simp [hww.symm, hw']
  set s' := s - (2 : ℤ) • pt w + (2 : ℤ) • pt w' with hs2
  have c1 : 2 * choices pos s' w = _ := choices_two sw (by simp [hs2, pt, sw, hww]) d1
  have c2 : 2 * choices pos s' w' = _ := choices_two sw' (by simp [hs2, pt, sw', hww.symm]) d2
  have c3 : choicesOff pos (insert w' (insert w U)) s' = choicesOff pos (insert w' (insert w U)) s :=
    choicesOff_congr fun v hv => by
      simp only [Set.mem_insert_iff, not_or] at hv
      simp [hs2, pt, hv.1, hv.2.1]
  rw [choicesOff_insert (s := s') hw, choicesOff_insert (s := s') hw2, choicesOff_insert (s := s) hw, choicesOff_insert (s := s) hw2, c3]
  calc _ = (orient pos s').card * ((2 * choices pos s' w) * (2 * choices pos s' w') * choicesOff pos (insert w' (insert w U)) s) := by ring
    _ = _ := by rw [c1, c2]; ring

end

end RotatorCurrents
