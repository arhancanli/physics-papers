/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Rest
import KagomeFront.GoodFine

/-! # The hypotheses of (8.1) from the invariant, for every line

`far_ofG`, `Fine.goodG`: as `far_of`, `Fine.good` in GoodFine; the line enters by `Gen.slack` only.  `low` (the last 34 edges of the chain have a direction of at least `g - 1`) stays a hypothesis: it is geometry and
comes from `Tagged`, `Round`, `Sector`, for every line alike. -/

namespace KagomeFront

open Pic

variable {ℓ : Gen.Line}

namespace Board

theorem far_ofG (Fl : ℓ.Full) {B : Board} {l : List ℕ} {T N J : ℕ} (hl : B.Rays l) (h2 : ∀ q ∈ l.tail, 2 ≤ q) (K : B.Kind T N) (hJ : 64 * ℓ.eta ≤ J)
    (cheap : ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) : B.a + 34 ≤ B.o := by
  have ao := B.a_le
  have on := B.o_lt
  have s := Gen.slack Fl (k := 50) (Gen.old_ge Fl ⟨true, l, 0⟩ (T := T) (N := N) K.small.1 h2) ((Int.ofNat_le.2 (Nat.add_le_add_left hJ _)).trans cheap)
  have s : (l.sum : ℤ) + 50 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a) := by exact_mod_cast s
  have num := hl.1
  rw [dirs_sum] at num
  have lp := (B.Γ.lip B.g B.o (B.n - B.o) (by omega)).2
  have lq := (B.Γ.lip B.g B.a (B.o - B.a) (by omega)).2
  rw [show B.o + (B.n - B.o) = B.n by omega] at lp
  rw [show B.a + (B.o - B.a) = B.o by omega] at lq
  omega

theorem Fine.goodG (Fl : ℓ.Full) {B : Board} {l : List ℕ} {T N J : ℕ} (hJ : 64 * ℓ.eta ≤ J) (F : B.Fine) (rm : 9 ≤ B.rr) (hl : B.Rays l) (h1 : ∀ q ∈ l, 1 ≤ q) (h2 : ∀ q ∈ l.tail, 2 ≤ q) (K : B.Kind T N)
    (low : ∀ j, j < 34 → B.g - 1 ≤ B.Γ.D (B.o - 1 - j)) (cheap : ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) : ∃ r, B.GoodL ℓ l r T N J := by
  have hL := Board.lengths hl h1 h2 rm
  have P := F.picture hl hL
  obtain ⟨r, C⟩ : ∃ r, B.Cls r T N := kind_cls K
  have ao := B.a_le
  have on := B.o_lt
  have far := far_ofG Fl hl h2 K hJ cheap
  refine ⟨r, hl, F.tips, hL, far, fun j hj => ?_, P, C, cheap⟩
  have f := P j (by omega)
  refine ⟨f.turn, f.free, f.line, f.two, fun _ => ?_, f.open_⟩
  have e : Beg.g ⟨true, l, 0⟩ = B.gt := (Board.gt_eq hl hL).symm
  rw [e]
  have := low j hj
  change B.g - B.Γ.D B.o - 1 ≤ B.Γ.D (B.o - 1 - j) - B.Γ.D B.o
  omega

end Board

end KagomeFront
