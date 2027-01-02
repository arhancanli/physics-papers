import TwoLevel.Statement
import TwoLevel.Sums
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Lemma 1 and the facts (F1), (F2) in the form in which the rules use them. -/

namespace TwoLevel

section family
variable {ι : Type*} {i₀ i₁ : ι} {y : ι → ℝ}

theorem summable_pow_ge (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ 1) {L N : ℕ} (hLN : L ≤ N)
    (hs : Summable fun i => y i ^ L) : Summable fun i => y i ^ N :=
  Summable.of_nonneg_of_le (fun i => pow_nonneg (h0 i) _)
    (fun i => pow_le_pow_of_le_one (h0 i) (h1 i) hLN) hs

/-- Powers `N` between `m₁ L` and `m₂ L`, the rest outside the first two. -/
theorem rest_pow_ge_le (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ 1) {L N m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hN : m * L ≤ N) (hs : Summable fun i => y i ^ L) {t : ℝ} (ht : rest i₀ i₁ (fun i => y i ^ L) ≤ t) :
    rest i₀ i₁ (fun i => y i ^ N) ≤ t ^ m := by
  have hLN : L ≤ N := le_trans (Nat.le_mul_of_pos_left L hm) hN
  have hp : ∀ i, 0 ≤ y i ^ L := fun i => pow_nonneg (h0 i) _
  calc rest i₀ i₁ (fun i => y i ^ N) ≤ rest i₀ i₁ (fun i => (y i ^ L) ^ m) := by
        refine rest_mono (summable_pow_ge h0 h1 hLN hs) (summable_pow hp hs hm) fun i _ _ => ?_
        rw [← pow_mul, mul_comm L m]; exact pow_le_pow_of_le_one (h0 i) (h1 i) hN
    _ ≤ rest i₀ i₁ (fun i => y i ^ L) ^ m := rest_pow_le hp hs hm
    _ ≤ t ^ m := pow_le_pow_left₀ (rest_nonneg fun i _ _ => hp i) ht m

theorem pow_lower (i : ι) (h0 : 0 ≤ y i) (h1 : y i ≤ 1) {L N m : ℕ} (hN : N ≤ m * L) :
    (y i ^ L) ^ m ≤ y i ^ N := by
  rw [← pow_mul, mul_comm L m]; exact pow_le_pow_of_le_one h0 h1 hN
end family

namespace RingSystem
variable (S : RingSystem) {b : ℝ}

theorem abs_anti (hb : 0 < b) : Antitone fun a => |S.κ b a| := antitone_nat_of_succ_le (S.ordered b hb)

theorem abs_zero (hb : 0 < b) : |S.κ b 0| = S.κ b 0 := abs_of_pos (S.top_pos b hb)

theorem abs_le_top (hb : 0 < b) (a : ℕ) : |S.κ b a| ≤ S.κ b 0 := by
  rw [← S.abs_zero hb]; exact S.abs_anti hb (Nat.zero_le a)

theorem topTwo (hb : 0 < b) {c : ℝ} (hc : 0 < c) : TopTwo (fun a => |S.κ b a| / c) 0 1 where
  ne := by decide
  nonneg a := by positivity
  le := div_le_div_of_nonneg_right (S.abs_anti hb (Nat.zero_le 1)) hc.le
  others a h0 h1 := div_le_div_of_nonneg_right (S.abs_anti hb (by omega)) hc.le

theorem summable_abs_pow (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) : Summable fun a => |S.κ b a| ^ N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_)
    ((S.summable_sq b hb).mul_left (S.κ b 0 ^ n))
  rw [pow_add, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (S.abs_le_top hb a) n) (sq_nonneg _)

theorem summable_ratio (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) (c : ℝ) :
    Summable fun a => (|S.κ b a| / c) ^ N := by
  simp only [div_pow]; exact (S.summable_abs_pow hb hN).div_const _

theorem Z_eq (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) : S.Z b N = ∑' a, S.κ b a ^ N := S.trace b hb N hN

theorem Z_even (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) (he : Even N) : S.Z b N = ∑' a, |S.κ b a| ^ N := by
  rw [S.Z_eq hb hN]; congr 1; funext a; exact (he.pow_abs _).symm

/-- `Z_N(b) = c^N ∑ (|κ|/c)^N` for even `N`. -/
theorem Z_ratio (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) (he : Even N) {c : ℝ} (hc : 0 < c) :
    S.Z b N = c ^ N * ∑' a, (|S.κ b a| / c) ^ N := by
  rw [S.Z_even hb hN he, ← tsum_mul_left]; congr 1; funext a
  rw [div_pow]; field_simp

theorem Z_nonneg (b : ℝ) (N : ℕ) : 0 ≤ S.Z b N := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem top_pow_le (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) (he : Even N) : S.κ b 0 ^ N ≤ S.Z b N := by
  rw [S.Z_even hb hN he]
  have := (S.summable_abs_pow hb hN).le_tsum 0 fun j _ => by positivity
  simpa [S.abs_zero hb] using this

theorem Z_pos (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) (he : Even N) : 0 < S.Z b N :=
  lt_of_lt_of_le (pow_pos (S.top_pos b hb) N) (S.top_pow_le hb hN he)

/-- (F2) for every ring, even or odd. -/
theorem Z_two_le (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) : S.Z (2 * b) N ≤ S.Z b N ^ 2 := by
  have h := tsum_sq_le (fun i : S.Λ N => (Real.exp_pos (-b * S.E N i)).le) (S.summable_exp b hb N hN)
  refine le_trans (le_of_eq ?_) h
  unfold Z; congr 1; funext i
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- (F2) in the limit of long rings: `α(2b) ≤ α(b)²`. -/
theorem top_two_le (hb : 0 < b) : S.κ (2 * b) 0 ≤ S.κ b 0 ^ 2 := by
  have h2b : 0 < 2 * b := by linarith
  have h1 := S.top_pos b hb
  have h2 := S.top_pos _ h2b
  by_contra hc
  push Not at hc
  set A := ∑' a, (|S.κ b a| / S.κ b 0) ^ 2 with hA
  have hx : 1 < S.κ (2 * b) 0 / S.κ b 0 ^ 2 := (one_lt_div (by positivity)).2 hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A ^ 2) hx
  have hN : 2 ≤ 2 * (n + 1) := by omega
  have he : Even (2 * (n + 1)) := even_two_mul _
  have k1 : S.κ (2 * b) 0 ^ (2 * (n + 1)) ≤ S.Z b (2 * (n + 1)) ^ 2 :=
    (S.top_pow_le h2b hN he).trans (S.Z_two_le hb hN)
  have k2 : S.Z b (2 * (n + 1)) ≤ S.κ b 0 ^ (2 * (n + 1)) * A := by
    rw [S.Z_ratio hb hN he h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Summable.tsum_le_tsum (fun a => ?_) (S.summable_ratio hb hN _) (S.summable_ratio hb le_rfl _)
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one h1).2 (S.abs_le_top hb a)) hN
  have k3 : S.κ (2 * b) 0 ^ (2 * (n + 1)) ≤ (S.κ b 0 ^ 2) ^ (2 * (n + 1)) * A ^ 2 := by
    refine k1.trans ((pow_le_pow_left₀ (S.Z_nonneg _ _) k2 2).trans (le_of_eq ?_))
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * (n + 1)) 2]
  have k4 : (S.κ (2 * b) 0 / S.κ b 0 ^ 2) ^ (2 * (n + 1)) ≤ A ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]; linarith
  have k5 := pow_le_pow_right₀ hx.le (show n ≤ 2 * (n + 1) by omega)
  linarith

theorem ratio_le_one (hb : 0 < b) (a : ℕ) : |S.κ b a| / S.κ b 0 ≤ 1 :=
  (div_le_one (S.top_pos b hb)).2 (S.abs_le_top hb a)

theorem ratio_zero (hb : 0 < b) : |S.κ b 0| / S.κ b 0 = 1 := by
  rw [S.abs_zero hb]; exact div_self (S.top_pos b hb).ne'

theorem ratio_two_le_one (hb : 0 < b) (a : ℕ) : |S.κ (2 * b) a| / S.κ b 0 ^ 2 ≤ 1 :=
  (div_le_one (pow_pos (S.top_pos b hb) 2)).2
    ((S.abs_le_top (by linarith) a).trans (S.top_two_le hb))

end RingSystem

/-! ## Two neighbouring inverse temperatures at one length -/

/-- What point 1 of Theorem 2 gives at `(L, b)`: `k = |κ_b| / α(b)`, `y = |κ_{2b}| / α(b)²`. -/
structure Pair (S : RingSystem) (L : ℕ) (b u d σ s : ℝ) : Prop where
  hu : rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L) ≤ u
  hd : 1 - d ≤ (|S.κ b 1| / S.κ b 0) ^ L
  d1 : d ≤ 1
  hs : rest 0 1 (fun a => (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ L) ≤ s
  hσ : σ ≤ ((|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ L) ^ 2 + ((|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ L) ^ 2
  hσ1 : σ - 1 ≤ ((|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ L) ^ 2
  σ0 : 0 ≤ σ

variable {S : RingSystem} {L : ℕ} {b u d σ s : ℝ}

theorem Pair.upper (h : Pair S L b u d σ s) (hb : 0 < b) (hL : 2 ≤ L) {N m₁ m₂ : ℕ} (hN : Even N)
    (h1 : 1 ≤ m₁) (hN1 : m₁ * L ≤ N) (hN2 : N ≤ m₂ * L) :
    S.Z (2 * b) N * (1 + (1 - d) ^ m₂) ^ 2 ≤ (2 + s ^ m₁) * S.Z b N ^ 2 := by
  have h2b : 0 < 2 * b := by linarith
  have hα := S.top_pos b hb
  have hLN : L ≤ N := le_trans (Nat.le_mul_of_pos_left L h1) hN1
  have hN' : 2 ≤ N := hL.trans hLN
  rw [S.Z_ratio hb hN' hN hα, S.Z_ratio h2b hN' hN (pow_pos hα 2)]
  rw [tsum_split (S.summable_ratio hb hN' _) (show (0 : ℕ) ≠ 1 by decide),
    tsum_split (S.summable_ratio h2b hN' _) (show (0 : ℕ) ≠ 1 by decide), S.ratio_zero hb, one_pow]
  have a1 := rest_pow_ge_le (i₀ := 0) (i₁ := 1) (fun a => by positivity) (S.ratio_two_le_one hb)
    (by omega) h1 hN1 (S.summable_ratio h2b hL _) h.hs
  have a2 : (|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ N ≤ 1 := pow_le_one₀ (by positivity) (S.ratio_two_le_one hb 0)
  have a3 : (|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ N ≤ 1 := pow_le_one₀ (by positivity) (S.ratio_two_le_one hb 1)
  have a4 : 0 ≤ rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ N) := rest_nonneg fun a _ _ => by positivity
  have a5 : (1 - d) ^ m₂ ≤ (|S.κ b 1| / S.κ b 0) ^ N :=
    (pow_le_pow_left₀ (by linarith [h.d1]) h.hd m₂).trans
      (pow_lower (y := fun a => |S.κ b a| / S.κ b 0) 1 (by positivity) (S.ratio_le_one hb 1) hN2)
  have a6 : 0 ≤ (1 - d) ^ m₂ := pow_nonneg (by linarith [h.d1]) _
  have a7 : 0 ≤ (|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ N := by positivity
  have a8 : 0 ≤ (|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ N := by positivity
  have a9 : 0 ≤ rest 0 1 (fun a => (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ N) := rest_nonneg fun a _ _ => by positivity
  generalize (|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ N = y0 at *
  generalize (|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ N = y1 at *
  generalize rest 0 1 (fun a => (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ N) = yr at *
  generalize rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ N) = kr at *
  generalize (|S.κ b 1| / S.κ b 0) ^ N = k1 at *
  have b1 : (1 + (1 - d) ^ m₂) ^ 2 ≤ (1 + k1 + kr) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have b2 := mul_le_mul (show y0 + y1 + yr ≤ 2 + s ^ m₁ by linarith) b1 (by positivity) (by linarith)
  have b3 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ (S.κ b 0 ^ 2) ^ N by positivity)
  calc _ = (S.κ b 0 ^ 2) ^ N * ((y0 + y1 + yr) * (1 + (1 - d) ^ m₂) ^ 2) := by ring
    _ ≤ _ := b3
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 2]; ring

theorem Pair.lower (h : Pair S L b u d σ s) (hb : 0 < b) (hL : 2 ≤ L) {N m₁ : ℕ} (hN : Even N)
    (h1 : 1 ≤ m₁) (hN1 : m₁ * L ≤ N) (hN2 : N ≤ 4 * L) :
    σ ^ 2 * S.Z b N ^ 2 ≤ 2 * S.Z (2 * b) N * (2 + u ^ m₁) ^ 2 := by
  have h2b : 0 < 2 * b := by linarith
  have hα := S.top_pos b hb
  have hLN : L ≤ N := le_trans (Nat.le_mul_of_pos_left L h1) hN1
  have hN' : 2 ≤ N := hL.trans hLN
  rw [S.Z_ratio hb hN' hN hα, S.Z_ratio h2b hN' hN (pow_pos hα 2)]
  rw [tsum_split (S.summable_ratio hb hN' _) (show (0 : ℕ) ≠ 1 by decide),
    tsum_split (S.summable_ratio h2b hN' _) (show (0 : ℕ) ≠ 1 by decide), S.ratio_zero hb, one_pow]
  have a1 := rest_pow_ge_le (i₀ := 0) (i₁ := 1) (fun a => by positivity) (S.ratio_le_one hb)
    (by omega) h1 hN1 (S.summable_ratio hb hL _) h.hu
  have a2 : (|S.κ b 1| / S.κ b 0) ^ N ≤ 1 := pow_le_one₀ (by positivity) (S.ratio_le_one hb 1)
  have a2' : 0 ≤ (|S.κ b 1| / S.κ b 0) ^ N := by positivity
  have a3 : 0 ≤ rest 0 1 (fun a => (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ N) :=
    rest_nonneg fun a _ _ => by positivity
  have a4 : 0 ≤ rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ N) := rest_nonneg fun a _ _ => by positivity
  have a5 := pow_lower (y := fun a => |S.κ (2 * b) a| / S.κ b 0 ^ 2) 0 (by positivity)
    (S.ratio_two_le_one hb 0) hN2
  have a6 := pow_lower (y := fun a => |S.κ (2 * b) a| / S.κ b 0 ^ 2) 1 (by positivity)
    (S.ratio_two_le_one hb 1) hN2
  have a7 := h.hσ
  have a8 := h.σ0
  generalize (|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ N = y0 at *
  generalize (|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ N = y1 at *
  generalize (|S.κ (2 * b) 0| / S.κ b 0 ^ 2) ^ L = x0 at *
  generalize (|S.κ (2 * b) 1| / S.κ b 0 ^ 2) ^ L = x1 at *
  generalize rest 0 1 (fun a => (|S.κ (2 * b) a| / S.κ b 0 ^ 2) ^ N) = yr at *
  generalize rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ N) = kr at *
  generalize (|S.κ b 1| / S.κ b 0) ^ N = k1 at *
  have b1 : (1 + k1 + kr) ^ 2 ≤ (2 + u ^ m₁) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have b2 : σ ^ 2 ≤ 2 * (y0 + y1 + yr) := by
    have c1 : σ ^ 2 ≤ (x0 ^ 2 + x1 ^ 2) ^ 2 := pow_le_pow_left₀ a8 a7 2
    linarith [sq_nonneg (x0 ^ 2 - x1 ^ 2)]
  have b3 := mul_le_mul b2 b1 (sq_nonneg _) (by linarith [sq_nonneg σ])
  have b4 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ (S.κ b 0 ^ 2) ^ N by positivity)
  calc _ = (S.κ b 0 ^ 2) ^ N * (σ ^ 2 * (1 + k1 + kr) ^ 2) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 2]; ring
    _ ≤ _ := b4
    _ = _ := by ring

end TwoLevel
