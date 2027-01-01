import KagomeGap.StartLine
/-! **The place `e` of the line `K'` seen from the start cell**. `place_sym`: a symmetry of the lattice carries `e` to `eS t`, the steps of `K'` below `e` to the line `LL` (StartLine.lean) and changes distances by at most 3.
For a step `u₂` the mirror image that exchanges `u₁` and `u₂` (`fl`) is used, for reflected boards `mir`. -/
namespace KagomeGap.Join
open KagomeFront Finset Kagome
/-- **the place**: a symmetry, the position `t`, the line, the distances -/
theorem place_sym {m : Bool} {c j : ℕ} {e : Site} (he : OnLine 1 c j (trS m e)) : ∃ (Y : Sym) (t : Fin 3), Y.G e = eS t ∧
    (∀ s, (OnLine 1 c j (trS m s) ∧ ht (trS m s) < ht (trS m e)) ↔ LL (t.1 : ℤ) (Y.G s).x (Y.G s).y (Y.G s).d) ∧
    ∀ (R : ℤ) (q : Tri), 0 ≤ R → hexa R ((Y.g q).x, (Y.g q).y) → hexa (R + 3) (q.x - e.x, q.y - e.y) := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = trS m e := ⟨_, rfl⟩
  have ex : e.x = (trS m ε).x ∧ e.y = (trS m ε).y := by
    rw [hε]; cases m
    · exact ⟨rfl, rfl⟩
    · constructor <;> simp [trS, mirS]
  rw [← hε] at he ⊢
  obtain ⟨X, Z, d⟩ := ε
  rcases on1.1 he with ⟨hd, h1, h2⟩ | ⟨hd, h1, h2⟩ <;> dsimp only at hd h1 h2 <;> subst hd
  · obtain ⟨v, hv⟩ : ∃ v : ℤ, v = (Z - X - 3 * (j : ℤ)) % 9 := ⟨_, rfl⟩
    rw [← hv] at h1 h2
    obtain ⟨t, ht'⟩ : ∃ t : Fin 3, (t.1 : ℤ) = v := ⟨⟨v.toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨(Sym.mm m).comp (Sym.tr (-X, v - Z)), t, ?_, fun s => ?_, fun R q R0 hq => ?_⟩
    · change mvS _ ((Sym.mm m).G e) = _
      rw [Sym.mm_G, ← hε]
      refine sext ?_ ?_ rfl
      · change X + -X = 0; omega
      · change Z + (v - Z) = (t.1 : ℤ); omega
    · rw [on1, ht']
      change _ ∧ (trS m s).y - (trS m s).x < Z - X ↔ LL v (((Sym.mm m).G s).x + -X) (((Sym.mm m).G s).y + (v - Z)) ((Sym.mm m).G s).d
      rw [Sym.mm_G]; exact A1 hv h1 h2 _ _ _
    · change hexa R (((Sym.mm m).g q).x + -X, ((Sym.mm m).g q).y + (v - Z)) at hq
      rw [Sym.mm_g] at hq
      rw [ex.1, ex.2]
      cases m <;> simp only [trT, trS, mirT, mirS, hexa, if_true, if_false, Bool.false_eq_true] at hq ⊢ <;> omega
  · obtain ⟨v, hv⟩ : ∃ v : ℤ, v = (Z - X - 3 * (j : ℤ)) % 9 := ⟨_, rfl⟩
    rw [← hv] at h1 h2
    obtain ⟨i, hi⟩ : ∃ i : ℤ, v = 2 * i + 3 := ⟨(v - 3) / 2, by omega⟩
    obtain ⟨t, ht'⟩ : ∃ t : Fin 3, (t.1 : ℤ) = i := ⟨⟨i.toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨(Sym.mm m).comp ((Sym.tr (-X - i, i - Z)).comp Sym.fl), t, ?_, fun s => ?_, fun R q R0 hq => ?_⟩
    · change flS (mvS _ ((Sym.mm m).G e)) = _
      rw [Sym.mm_G, ← hε]
      refine sext ?_ ?_ rfl
      · change -(X + (-X - i)) - (Z + (i - Z)) - (if (2 : Fin 3) = 0 then 1 else 0) = 0; rw [if_neg (by decide)]; omega
      · change Z + (i - Z) = (t.1 : ℤ); omega
    · rw [on1, ht']
      change _ ∧ (trS m s).y - (trS m s).x < Z - X ↔ LL i (-(((Sym.mm m).G s).x + (-X - i)) - (((Sym.mm m).G s).y + (i - Z)) - (if ((Sym.mm m).G s).d = 0 then 1 else 0)) (((Sym.mm m).G s).y + (i - Z)) (p12 ((Sym.mm m).G s).d)
      rw [Sym.mm_G]; exact A2 hv h1 h2 hi _ _ _
    · change hexa R (-(((Sym.mm m).g q).x + (-X - i)) - (((Sym.mm m).g q).y + (i - Z)) - (if ((Sym.mm m).g q).up = true then 1 else 0), ((Sym.mm m).g q).y + (i - Z)) at hq
      rw [Sym.mm_g] at hq
      rw [ex.1, ex.2]
      have u : (if (trT m q).up = true then (1 : ℤ) else 0) = 0 ∨ (if (trT m q).up = true then (1 : ℤ) else 0) = 1 := by split_ifs <;> simp
      generalize (if (trT m q).up = true then (1 : ℤ) else 0) = w at hq u
      cases m <;> simp only [trT, trS, mirT, mirS, hexa, if_true, if_false, Bool.false_eq_true] at hq ⊢ <;> omega
#print axioms place_sym
end KagomeGap.Join
