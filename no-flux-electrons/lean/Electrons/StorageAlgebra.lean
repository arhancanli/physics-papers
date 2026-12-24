/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SortedExponentials

/-!
# Elimination of storage modes, step by step (algebra)

`I`: micro-steps, `S`: kinds of letters.  At the micro-step `i` the operator is `(1 + ∑_s ℓ_{i,s}) γ_i`; `ℓ_{i,s}` puts one electron into the storage
mode `(i,s)`, or takes one from it; `b_{i,s}` empties (fills) this mode again; `f_i` is the projection on the starting state of the storage of `i`.
`read`: `F · (b-letters z, beginning with the last step) · ∏_i (1 + ∑ ℓ_i) γ_i · F = ± ∏_i Q_i γ_i · F`, with the electron operator `q_{i,s}` at every micro-step
that has the one letter `s`, `1` where there is no letter, and `0` as soon as one micro-step has two letters; `±` is the sign of the reversal of the
letters.  So a trace with storage letters is a trace of electron operators SORTED BY TIME.
-/

open Matrix Finset

noncomputable section

namespace EF

section storage
variable {I S m : Type} [Fintype S] [LinearOrder S] [Fintype m] [DecidableEq m]

/-- The relations that are used. -/
structure Storage (b q ℓ : I → S → Matrix m m ℂ) (f γ : I → Matrix m m ℂ) : Prop where
  bb : ∀ i s j t, b i s * b j t = -(b j t * b i s)
  bf : ∀ i s, b i s * f i = 0
  ff : ∀ i, f i * f i = f i
  fb : ∀ i j s, i ≠ j → Commute (f i) (b j s)
  fl : ∀ i j s, i ≠ j → Commute (f i) (ℓ j s)
  fg : ∀ i j, Commute (f i) (γ j)
  fq : ∀ i j s, Commute (f i) (q j s)
  fc : ∀ i j, Commute (f i) (f j)
  lf : ∀ i s, f i * ℓ i s * f i = 0
  bl : ∀ i s, b i s * ℓ i s * f i = q i s * f i
  bc : ∀ i s t, s ≠ t → Commute (b i s) (ℓ i t)
  qb : ∀ i s j t, q i s * b j t = -(b j t * q i s)
  gb : ∀ i j t, Commute (γ i) (b j t)

/-- One micro-step. -/
def MM (ℓ : I → S → Matrix m m ℂ) (γ : I → Matrix m m ℂ) (i : I) : Matrix m m ℂ := (1 + ∑ s, ℓ i s) * γ i
/-- The electron operator that belongs to the letters `z` of one micro-step. -/
def Qo (q : I → S → Matrix m m ℂ) (i : I) (z : Finset S) : Matrix m m ℂ := if z.card = 0 then 1 else if z.card = 1 then ∑ s ∈ z, q i s else 0
/-- The letters of all micro-steps, beginning with the last step. -/
def BL (b : I → S → Matrix m m ℂ) (z : I → Finset S) : List I → Matrix m m ℂ
  | [] => 1
  | i :: l => BL b z l * Bz (b i) (z i)

theorem Bz_split {B : S → Matrix m m ℂ} (hB : ∀ u v, B u * B v = -(B v * B u)) {z : Finset S} {u : S} (hu : u ∈ z) :
    Bz B z = (GD.sg u (z.erase u) : ℂ) • (Bz B (z.erase u) * B u) := by
  have h := Bz_mul hB (z.erase u) u
  rw [ite_eq_right (notMem_erase u z), insert_erase hu] at h
  rw [h, smul_smul, ← Complex.ofReal_mul, GD.sg_sq, Complex.ofReal_one, one_smul]

theorem Bz_single {B : S → Matrix m m ℂ} (hB : ∀ u v, B u * B v = -(B v * B u)) (s : S) : Bz B {s} = B s := by
  rw [Bz_split hB (mem_singleton_self s), erase_singleton, Bz_empty, one_mul, PG.sg_min (by simp), Complex.ofReal_one, one_smul]

theorem odd_Bz {B : S → Matrix m m ℂ} (hB : ∀ u v, B u * B v = -(B v * B u)) {X : Matrix m m ℂ} (hX : ∀ u, X * B u = -(B u * X)) (z : Finset S) :
    X * Bz B z = (-1 : ℂ) ^ z.card • (Bz B z * X) := by
  induction z using Finset.induction_on with
  | empty => rw [Bz_empty, mul_one, one_mul, card_empty, pow_zero, one_smul]
  | insert u z hu ih =>
    have h1 := Bz_split hB (mem_insert_self u z)
    rw [erase_insert hu] at h1
    rw [h1, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hX, card_insert_of_notMem hu, pow_succ]
    rw [mul_neg, ← mul_assoc, smul_neg, smul_neg, mul_neg_one, neg_smul, smul_comm]

theorem comm_Bz {B : S → Matrix m m ℂ} (hB : ∀ u v, B u * B v = -(B v * B u)) {X : Matrix m m ℂ} (hX : ∀ u, Commute X (B u)) (z : Finset S) :
    Commute X (Bz B z) := by
  induction z using Finset.induction_on with
  | empty => rw [Bz_empty]; exact Commute.one_right _
  | insert u z hu ih =>
    have h1 := Bz_split hB (mem_insert_self u z)
    rw [erase_insert hu] at h1
    rw [h1]; exact (ih.mul_right (hX u)).smul_right _

theorem comm_list {X : Matrix m m ℂ} (g : I → Matrix m m ℂ) (l : List I) (h : ∀ j ∈ l, Commute X (g j)) : Commute X (l.map g).prod := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (h i List.mem_cons_self).mul_right (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

variable {b q ℓ : I → S → Matrix m m ℂ} {f γ : I → Matrix m m ℂ} (h : Storage b q ℓ f γ)
include h

theorem comm_BL {X : Matrix m m ℂ} (z : I → Finset S) (l : List I) (hX : ∀ j ∈ l, ∀ s, Commute X (b j s)) : Commute X (BL b z l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    exact (ih fun j hj => hX j (List.mem_cons_of_mem _ hj)).mul_right (comm_Bz (fun u v => h.bb i u i v) (hX i List.mem_cons_self) _)

theorem odd_BL {X : Matrix m m ℂ} (hX : ∀ j s, X * b j s = -(b j s * X)) (z : I → Finset S) (l : List I) :
    X * BL b z l = (-1 : ℂ) ^ (l.map fun i => (z i).card).sum • (BL b z l * X) := by
  induction l with
  | nil => simp [BL]
  | cons i l ih =>
    show X * (BL b z l * Bz (b i) (z i)) = _ • (BL b z l * Bz (b i) (z i) * X)
    rw [← mul_assoc, ih, smul_mul_assoc, mul_assoc, odd_Bz (fun u v => h.bb i u i v) (hX i), List.map_cons, List.sum_cons, mul_smul_comm, smul_smul,
      ← pow_add, add_comm, mul_assoc]

/-- One micro-step between two projections. -/
theorem micro (i : I) (z : Finset S) : f i * Bz (b i) z * (1 + ∑ s, ℓ i s) * f i = Qo q i z * f i := by
  have hB : ∀ u v, b i u * b i v = -(b i v * b i u) := fun u v => h.bb i u i v
  have k0 : z.Nonempty → Bz (b i) z * f i = 0 := fun ⟨u, hu⟩ => by
    rw [Bz_split hB hu, smul_mul_assoc, mul_assoc, h.bf, mul_zero, smul_zero]
  have k1 : ∀ t, (∃ u ∈ z, u ≠ t) → Bz (b i) z * ℓ i t * f i = 0 := fun t ⟨u, hu, hut⟩ => by
    have h1 : b i u * ℓ i t * f i = 0 := by rw [(h.bc i u t hut).eq, mul_assoc, h.bf, mul_zero]
    rw [Bz_split hB hu, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (b i u), h1, mul_zero, smul_zero]
  have e1 : f i * Bz (b i) z * (1 + ∑ s, ℓ i s) * f i = f i * (Bz (b i) z * f i) + ∑ s, f i * (Bz (b i) z * ℓ i s * f i) := by
    rw [mul_add, add_mul, mul_one, mul_sum, sum_mul]
    congr 1
    · rw [mul_assoc]
    · exact sum_congr rfl fun s _ => by simp only [mul_assoc]
  rw [e1]
  unfold Qo
  split_ifs with h0 h1
  · rw [card_eq_zero.1 h0, Bz_empty]
    simp only [one_mul]
    rw [h.ff, sum_eq_zero fun s _ => by rw [← mul_assoc]; exact h.lf i s, add_zero]
  · obtain ⟨s, rfl⟩ := card_eq_one.1 h1
    rw [k0 ⟨s, mem_singleton_self s⟩, mul_zero, zero_add, sum_singleton, sum_eq_single s]
    · rw [Bz_single hB, h.bl, ← mul_assoc, (h.fq i i s).eq, mul_assoc, h.ff]
    · intro t _ ht; rw [k1 t ⟨s, mem_singleton_self s, Ne.symm ht⟩, mul_zero]
    · intro h'; exact absurd (mem_univ _) h'
  · have hc : 1 < z.card := by omega
    rw [k0 (card_pos.1 (by omega)), mul_zero, zero_add, zero_mul]
    exact sum_eq_zero fun t _ => by
      obtain ⟨u, hu, hut⟩ := exists_mem_ne hc t
      rw [k1 t ⟨u, hu, hut⟩, mul_zero]

/-- **Storage letters are electron operators sorted by time.** -/
theorem read (z : I → Finset S) (l : List I) (hl : l.Nodup) : (l.map f).prod * BL b z l * (l.map (MM ℓ γ)).prod * (l.map f).prod
    = (-1 : ℂ) ^ Nat.choose (l.map fun i => (z i).card).sum 2 • ((l.map fun i => Qo q i (z i) * γ i).prod * (l.map f).prod) := by
  induction l with
  | nil => simp [BL]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    have hne : ∀ j ∈ l, i ≠ j := fun j hj e => hi (e ▸ hj)
    have ih := ih hl'
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    show f i * (l.map f).prod * (BL b z l * Bz (b i) (z i)) * ((1 + ∑ s, ℓ i s) * γ i * (l.map (MM ℓ γ)).prod) * (f i * (l.map f).prod) = _
    set Fl := (l.map f).prod
    set Bl := BL b z l with hBl
    set Bi := Bz (b i) (z i)
    set Li := 1 + ∑ s, ℓ i s
    set Ml := (l.map (MM ℓ γ)).prod
    set Rl := (l.map fun i => Qo q i (z i) * γ i).prod
    set c := (l.map fun i => (z i).card).sum
    have hF : Commute (f i) Fl := comm_list f l fun j _ => h.fc i j
    have hA : Commute (f i) (Fl * Bl) := hF.mul_right (comm_BL h z l fun j hj s => h.fb i j s (hne j hj))
    have hM : Commute (f i) Ml := comm_list _ l fun j hj =>
      ((Commute.one_right _).add_right (Commute.sum_right _ _ _ fun s _ => h.fl i j s (hne j hj))).mul_right (h.fg i j)
    have hG : Commute (f i) (γ i * Ml) := (h.fg i i).mul_right hM
    have hC : Commute (f i) (γ i * Ml * Fl) := hG.mul_right hF
    have hFq : ∀ s, Commute Fl (q i s) := fun s => (comm_list f l fun j _ => (h.fq j i s).symm).symm
    have hFg : Commute Fl (γ i) := (comm_list f l fun j _ => (h.fg j i).symm).symm
    have hE : Commute (Fl * Bl) (γ i) := hFg.mul_left (comm_BL h z l fun j _ s => h.gb i j s).symm
    have mic := micro h i (z i)
    set Qi := Qo q i (z i) with hQi
    have hD : Commute Fl Qi := by
      rw [hQi]; unfold Qo; split_ifs
      · exact Commute.one_right _
      · exact Commute.sum_right _ _ _ fun s _ => hFq s
      · exact Commute.zero_right _
    have hQ : Bl * Qi = (-1 : ℂ) ^ ((z i).card * c) • (Qi * Bl) := by
      rw [hQi]; unfold Qo; split_ifs with h0 h1
      · rw [h0, zero_mul, pow_zero, one_smul, mul_one, one_mul]
      · have hodd : (∑ s ∈ z i, q i s) * Bl = (-1 : ℂ) ^ c • (Bl * ∑ s ∈ z i, q i s) := odd_BL h (fun j s => by
          rw [sum_mul, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun t _ => h.qb i t j s) z l
        rw [hodd, h1, one_mul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
      · rw [mul_zero, zero_mul, smul_zero]
    have sgn : Qi = 0 ∨ (-1 : ℂ) ^ ((z i).card * c) * (-1 : ℂ) ^ Nat.choose c 2 = (-1 : ℂ) ^ Nat.choose ((z i).card + c) 2 := by
      rcases Nat.lt_or_ge (z i).card 2 with h2 | h2
      · right
        interval_cases hz : (z i).card
        · rw [zero_mul, pow_zero, one_mul, zero_add]
        · rw [one_mul, ← pow_add, add_comm 1 c, Nat.choose_succ_succ' c 1, Nat.choose_one_right]
      · left; rw [hQi]; unfold Qo; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    calc f i * Fl * (Bl * Bi) * (Li * γ i * Ml) * (f i * Fl) = (f i * (Fl * Bl)) * Bi * Li * ((γ i * Ml) * f i) * Fl := by simp only [mul_assoc]
      _ = ((Fl * Bl) * f i) * Bi * Li * (f i * (γ i * Ml)) * Fl := by rw [hA.eq, ← hG.eq]
      _ = (Fl * Bl) * (f i * Bi * Li * f i) * ((γ i * Ml) * Fl) := by simp only [mul_assoc]
      _ = Fl * (Bl * Qi) * (f i * (γ i * Ml * Fl)) := by rw [mic]; simp only [mul_assoc]
      _ = (-1 : ℂ) ^ ((z i).card * c) • ((Fl * Qi) * Bl * (γ i * Ml * Fl * f i)) := by
          rw [hQ, hC.eq]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (-1 : ℂ) ^ ((z i).card * c) • (Qi * ((Fl * Bl) * γ i) * (Ml * Fl * f i)) := by rw [hD.eq]; simp only [mul_assoc]
      _ = (-1 : ℂ) ^ ((z i).card * c) • (Qi * γ i * (Fl * Bl * Ml * Fl) * f i) := by rw [hE.eq]; simp only [mul_assoc]
      _ = ((-1 : ℂ) ^ ((z i).card * c) * (-1 : ℂ) ^ Nat.choose c 2) • (Qi * γ i * Rl * (Fl * f i)) := by
          rw [ih]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = (-1 : ℂ) ^ Nat.choose ((z i).card + c) 2 • (Qi * γ i * Rl * (f i * Fl)) := by
          rw [← hF.eq]
          rcases sgn with h0 | h0
          · rw [h0]; simp only [zero_mul, smul_zero]
          · rw [h0]
end storage
end EF
