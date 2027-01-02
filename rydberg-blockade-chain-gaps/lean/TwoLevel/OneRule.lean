import TwoLevel.Levels
import TwoLevel.Odd

/-! The rule for one level (Section 3 of the paper), for even and odd rings. -/

namespace TwoLevel

theorem one_weights {ι : Type*} {w : ι → ℝ} {i₀ : ι} (h0 : ∀ i, 0 ≤ w i) (hs : Summable w)
    (h1 : ∑' i, w i = 1) (hm : ∀ i, w i ≤ w i₀) {y r : ℝ} (hP : 1 - y ≤ ∑' i, w i ^ 2)
    (hr : y ≤ 2 * r * (1 - r)) (r2 : r < 1 / 2) :
    1 - w i₀ ≤ r ∧ (1 - r) ^ 4 * (∑' i, w i ^ 2) ^ 2 ≤ ((1 - r) ^ 2 + r ^ 2) ^ 2 * ∑' i, w i ^ 4 := by
  classical
  have s2 := summable_pow h0 hs (k := 2) (by norm_num)
  have s4 := summable_pow h0 hs (k := 4) (by norm_num)
  have e1 := hs.tsum_eq_add_tsum_ite i₀
  have e2 := s2.tsum_eq_add_tsum_ite i₀
  have hs' : Summable fun i => if i = i₀ then 0 else w i :=
    Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact h0 i])
      (fun i => by split_ifs <;> [exact h0 i; exact le_rfl]) hs
  have q := tsum_sq_le (X := fun i => if i = i₀ then 0 else w i)
    (fun i => by beta_reduce; split_ifs <;> [exact le_rfl; exact h0 i]) hs'
  have q' : ∑' i, (if i = i₀ then 0 else w i) ^ 2 = ∑' i, if i = i₀ then 0 else w i ^ 2 := by
    congr 1; funext i; split_ifs <;> simp
  rw [q'] at q
  have f1 := tsum_sq_le_mul h0 hs hm
  have f4 := s4.le_tsum i₀ fun i _ => by positivity
  have f2 := s2.le_tsum i₀ fun i _ => by positivity
  rw [h1] at e1 f1
  have hW : ∑' i, (if i = i₀ then 0 else w i) = 1 - w i₀ := by linarith
  rw [hW] at q
  generalize ∑' i, w i ^ 4 = P4 at *
  generalize ∑' i, w i ^ 2 = P at *
  generalize w i₀ = a at *
  have hr4 : 2 * r * (1 - r) ≤ 1 / 2 := by nlinarith [sq_nonneg (1 - 2 * r)]
  have ha : 1 / 2 ≤ a := by linarith
  have ha1 : a ≤ 1 := by
    have : (0 : ℝ) ≤ ∑' i, if i = i₀ then 0 else w i :=
      tsum_nonneg fun i => by split_ifs <;> [exact le_rfl; exact h0 i]
    linarith
  have hP2 : P ≤ a ^ 2 + (1 - a) ^ 2 := by linarith
  have m1 : 1 - a ≤ r := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (sub_pos.2 hc) (show 0 < a - r by linarith)]
  refine ⟨m1, ?_⟩
  have r0 : 0 ≤ r := by linarith
  have b1 : (1 - r) * (1 - a) ≤ a * r := by linarith
  have b2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) b1 2
  have b3 : (1 - r) ^ 2 * P ≤ a ^ 2 * ((1 - r) ^ 2 + r ^ 2) := by
    have := mul_le_mul_of_nonneg_left hP2 (sq_nonneg (1 - r)); linarith
  have hP0 : 0 ≤ P := by linarith [sq_nonneg a]
  have b4 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hP0) b3 2
  have b5 := mul_le_mul_of_nonneg_left f4 (sq_nonneg ((1 - r) ^ 2 + r ^ 2))
  calc _ = ((1 - r) ^ 2 * P) ^ 2 := by ring
    _ ≤ _ := b4
    _ = ((1 - r) ^ 2 + r ^ 2) ^ 2 * a ^ 4 := by ring
    _ ≤ _ := b5

variable {S : RingSystem} {L N : ℕ} {b y r : ℝ}

theorem kappa_one (hb : 0 < b) (hL : 2 ≤ L) (he : Even L) (h : (1 - y) * S.Z b L ^ 2 ≤ S.Z b (2 * L))
    (hr : y ≤ 2 * r * (1 - r)) (r2 : r < 1 / 2) :
    (1 - r) ^ 4 * S.Z b (2 * L) ^ 2 ≤ ((1 - r) ^ 2 + r ^ 2) ^ 2 * S.Z b (4 * L) ∧
    ∀ k, r ≤ k * (1 - r) →
      (|S.κ b 1| / S.κ b 0) ^ L + rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L) ≤ k := by
  have hZ := S.Z_pos hb hL he
  have hα := S.top_pos b hb
  have s1 := S.summable_abs_pow hb hL
  have hsum : ∑' a, |S.κ b a| ^ L / S.Z b L = 1 := by
    rw [tsum_div_const, ← S.Z_even hb hL he]; exact div_self hZ.ne'
  have hp : ∀ k : ℕ, 1 ≤ k → ∑' a, (|S.κ b a| ^ L / S.Z b L) ^ k = S.Z b (k * L) / S.Z b L ^ k := fun k hk => by
    simp only [div_pow, ← pow_mul]
    rw [tsum_div_const, mul_comm L k, ← S.Z_even hb (hL.trans (Nat.le_mul_of_pos_left L hk)) (he.mul_left k)]
  obtain ⟨m1, m2⟩ := one_weights (w := fun a => |S.κ b a| ^ L / S.Z b L) (i₀ := 0) (y := y) (r := r)
    (fun a => by positivity) (s1.div_const _) hsum
    (fun a => div_le_div_of_nonneg_right (by
      rw [S.abs_zero hb]; exact pow_le_pow_left₀ (abs_nonneg _) (S.abs_le_top hb a) L) hZ.le)
    (by rw [hp 2 (by norm_num), le_div_iff₀ (by positivity)]; exact h) hr r2
  rw [hp 2 (by norm_num), hp 4 (by norm_num)] at m2
  constructor
  · have hZ4 : 0 < S.Z b L ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_right m2 hZ4.le
    have t1 : (1 - r) ^ 4 * (S.Z b (2 * L) / S.Z b L ^ 2) ^ 2 * S.Z b L ^ 4 = (1 - r) ^ 4 * S.Z b (2 * L) ^ 2 := by
      field_simp
    have t2 : ((1 - r) ^ 2 + r ^ 2) ^ 2 * (S.Z b (4 * L) / S.Z b L ^ 4) * S.Z b L ^ 4 =
        ((1 - r) ^ 2 + r ^ 2) ^ 2 * S.Z b (4 * L) := by field_simp
    rwa [t1, t2] at this
  · intro k hk
    have hr1 : 0 < 1 - r := by linarith
    have hαL := pow_pos hα L
    have hZr := S.Z_ratio hb hL he hα
    rw [tsum_split (S.summable_ratio hb hL _) (show (0 : ℕ) ≠ 1 by decide), S.ratio_zero hb, one_pow] at hZr
    simp only [S.abs_zero hb] at m1
    have t3 : (1 - r) * S.Z b L ≤ S.κ b 0 ^ L := by
      have : 1 - r ≤ S.κ b 0 ^ L / S.Z b L := by linarith
      rwa [le_div_iff₀ hZ] at this
    rw [hZr] at t3
    have t4 : (1 - r) * (1 + (|S.κ b 1| / S.κ b 0) ^ L + rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L)) ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hαL; linarith
    refine le_of_mul_le_mul_right ?_ hr1
    linarith

theorem level_one (hb : 0 < b) (hN : 2 ≤ N) (hZ : 0 < S.Z b N) (h : (1 - y) * S.Z b N ^ 2 ≤ S.Z (2 * b) N)
    (hr : y ≤ 2 * r * (1 - r)) (r2 : r < 1 / 2) :
    (1 - r) ^ 4 * S.Z (2 * b) N ^ 2 ≤ ((1 - r) ^ 2 + r ^ 2) ^ 2 * S.Z (4 * b) N ∧
    ∀ g Γ, Real.exp g ≤ Γ → r * Γ ≤ 1 - r → OneLevel S N (g / b) := by
  have hpos := S.w_pos hZ
  have s1 := S.summable_w hb hN
  have hsum := S.tsum_w hZ
  have hn : Nonempty (S.Λ N) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    rw [tsum_empty] at hsum; exact zero_ne_one hsum
  obtain ⟨j⟩ := hn
  obtain ⟨i₀, -, hm⟩ := exists_max hpos s1 (s := Set.univ) ⟨j, trivial⟩
  have hZ2 : 0 < S.Z b N ^ 2 := by positivity
  have hZ4 : 0 < S.Z b N ^ 4 := by positivity
  rw [S.Z_2 hZ] at h
  have h' : 1 - y ≤ ∑' i, S.w b N i ^ 2 := le_of_mul_le_mul_right (by linarith) hZ2
  obtain ⟨m1, m2⟩ := one_weights (fun i => (hpos i).le) s1 hsum (fun i => hm i trivial) h' hr r2
  constructor
  · rw [S.Z_2 hZ, S.Z_4 hZ]
    have := mul_le_mul_of_nonneg_left m2 hZ4.le
    linarith
  · intro g Γ hΓ hrΓ
    refine ⟨i₀, fun i hi => ?_⟩
    have c0 : S.w b N i + S.w b N i₀ ≤ 1 := by
      classical
      rw [← hsum, ← Finset.sum_pair hi]
      exact s1.sum_le_tsum _ fun i _ => (hpos i).le
    have hr0 : 0 ≤ r := by linarith [hpos i]
    have c1 : S.w b N i * Real.exp g ≤ S.w b N i₀ :=
      (mul_le_mul (show S.w b N i ≤ r by linarith) hΓ (Real.exp_pos _).le hr0).trans (by linarith)
    have hE : S.w b N i₀ = S.w b N i * Real.exp (b * (S.E N i - S.E N i₀)) := by
      unfold RingSystem.w; rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    rw [hE] at c1
    have c5 := Real.exp_le_exp.1 (le_of_mul_le_mul_left c1 (hpos i))
    have : g / b ≤ S.E N i - S.E N i₀ := by rw [div_le_iff₀ hb]; linarith
    linarith

/-- The numbers of one step of the rule for one level. -/
structure OneRow (p q p' q' Γ : ℝ) where
  (r₁ r₂ ra ka rb kb h τ r : ℝ)
  p0 : p ≤ 1
  q0 : q ≤ 1
  p0' : p' ≤ 1
  hr₁ : 1 - (1 - q) * (1 - p) ^ 2 ≤ 2 * r₁ * (1 - r₁)
  r₁2 : r₁ < 1 / 2
  hp' : (1 - p') * ((1 - r₁) ^ 2 + r₁ ^ 2) ^ 2 ≤ (1 - r₁) ^ 4
  hr₂ : 1 - (1 - p') * (1 - q) ^ 2 ≤ 2 * r₂ * (1 - r₂)
  r₂2 : r₂ < 1 / 2
  hq' : (1 - q') * ((1 - r₂) ^ 2 + r₂ ^ 2) ^ 2 ≤ (1 - r₂) ^ 4
  hra : p ≤ 2 * ra * (1 - ra)
  ra2 : ra < 1 / 2
  hka : ra ≤ ka * (1 - ra)
  hrb : p' ≤ 2 * rb * (1 - rb)
  rb2 : rb < 1 / 2
  hkb : rb ≤ kb * (1 - rb)
  kb1 : kb < 1
  h0 : 0 < h
  hh : h * (1 + kb) ≤ 1 - q
  hτ : τ * (1 + ka ^ 2) ^ 2 ≤ h ^ 2 * (1 - kb)
  hr : 1 - τ ≤ 2 * r * (1 - r)
  r2 : r < 1 / 2
  hΓ : r * Γ ≤ 1 - r

variable {p q p' q' Γ : ℝ}

theorem one_step (hb : 0 < b) (hL : 2 ≤ L) (he : Even L) (D : OneData S L b p q) (n : OneRow p q p' q' Γ) :
    OneData S (2 * L) (2 * b) p' q' ∧ ∀ g, Real.exp g ≤ Γ → ∀ N, 2 * L ≤ N → N ≤ 4 * L → OneLevel S N (g / b) := by
  have h2b : 0 < 2 * b := by linarith
  have hL2 : 2 ≤ 2 * L := by omega
  have hL4 : 2 ≤ 4 * L := by omega
  have e2L : Even (2 * L) := even_two_mul L
  have e4L : Even (4 * L) := by rw [show 4 * L = 2 * (2 * L) by ring]; exact even_two_mul _
  have q4 : 2 * (2 * b) = 4 * b := by ring
  have q4L : 2 * (2 * L) = 4 * L := by ring
  have hp1 : 0 ≤ 1 - p := by linarith [n.p0]
  have hq1 : 0 ≤ 1 - q := by linarith [n.q0]
  have hp1' : 0 ≤ 1 - p' := by linarith [n.p0']
  have D1 := D.length
  have D2 := D.temperature
  have z1 := S.Z_nonneg b L
  have z2 := S.Z_nonneg b (2 * L)
  have z3 := S.Z_nonneg (2 * b) L
  have z4 := S.Z_nonneg (2 * b) (2 * L)
  have z5 := S.Z_nonneg b (4 * L)
  have F1 := S.Z_two_le hb hL
  have E1 : (1 - (1 - (1 - q) * (1 - p) ^ 2)) * S.Z (2 * b) L ^ 2 ≤ S.Z (2 * b) (2 * L) := by
    have a1 : ((1 - p) * S.Z (2 * b) L) ^ 2 ≤ S.Z b (2 * L) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hp1 z3) ((mul_le_mul_of_nonneg_left F1 hp1).trans D1) 2
    have a2 := mul_le_mul_of_nonneg_left a1 hq1
    linarith
  obtain ⟨A1, -⟩ := kappa_one h2b hL he E1 n.hr₁ n.r₁2
  have hc1 : 0 < ((1 - n.r₁) ^ 2 + n.r₁ ^ 2) ^ 2 := by
    have : 0 < 1 - n.r₁ := by linarith [n.r₁2]
    positivity
  have B1 : (1 - p') * S.Z (2 * b) (2 * L) ^ 2 ≤ S.Z (2 * b) (4 * L) := by
    refine le_of_mul_le_mul_left ?_ hc1
    linarith [mul_le_mul_of_nonneg_right n.hp' (sq_nonneg (S.Z (2 * b) (2 * L)))]
  -- F2 along the ring
  have F3 : S.Z b (4 * L) ≤ S.Z b (2 * L) ^ 2 := by
    have := tsum_sq_le (fun a => pow_nonneg (abs_nonneg (S.κ b a)) (2 * L)) (S.summable_abs_pow hb hL2)
    rw [← S.Z_even hb hL2 e2L] at this
    refine le_trans (le_of_eq ?_) this
    rw [S.Z_even hb hL4 e4L]; congr 1; funext a; rw [← pow_mul]; congr 1; ring
  have E2 : (1 - (1 - (1 - p') * (1 - q) ^ 2)) * S.Z b (4 * L) ^ 2 ≤ S.Z (2 * b) (4 * L) := by
    have a1 : ((1 - q) * S.Z b (4 * L)) ^ 2 ≤ S.Z (2 * b) (2 * L) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hq1 z5) ((mul_le_mul_of_nonneg_left F3 hq1).trans D2) 2
    have a2 := mul_le_mul_of_nonneg_left a1 hp1'
    linarith
  obtain ⟨A2, -⟩ := level_one hb hL4 (S.Z_pos hb hL4 e4L) E2 n.hr₂ n.r₂2
  have hc2 : 0 < ((1 - n.r₂) ^ 2 + n.r₂ ^ 2) ^ 2 := by
    have : 0 < 1 - n.r₂ := by linarith [n.r₂2]
    positivity
  have B2 : (1 - q') * S.Z (2 * b) (4 * L) ^ 2 ≤ S.Z (4 * b) (4 * L) := by
    refine le_of_mul_le_mul_left ?_ hc2
    linarith [mul_le_mul_of_nonneg_right n.hq' (sq_nonneg (S.Z (2 * b) (4 * L)))]
  refine ⟨⟨by rw [q4L]; exact B1, by rw [q4L, q4]; exact B2⟩, fun g hg N hN1 hN2 => ?_⟩
  have hN : 2 ≤ N := hL2.trans hN1
  -- weights of the eigenvalues at b (length L) and at 2b (length 2L)
  have Ka := (kappa_one hb hL he D1 n.hra n.ra2).2 _ n.hka
  have Kb := (kappa_one h2b hL2 e2L (by rw [q4L]; exact B1) n.hrb n.rb2).2 _ n.hkb
  have hα := S.top_pos b hb
  have hα2 := pow_pos hα 2
  have hβ := S.top_pos _ h2b
  have ka0 : 0 ≤ (|S.κ b 1| / S.κ b 0) ^ L := by positivity
  have ka1 : 0 ≤ rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L) := rest_nonneg fun a _ _ => by positivity
  have U1 : (|S.κ b 1| / S.κ b 0) ^ N + rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ N) ≤ n.ka ^ 2 := by
    have c1 := rest_pow_ge_le (i₀ := 0) (i₁ := 1) (fun a => by positivity) (S.ratio_le_one hb)
      (by omega) (by norm_num) hN1 (S.summable_ratio hb hL _) le_rfl
    have c2 : (|S.κ b 1| / S.κ b 0) ^ N ≤ ((|S.κ b 1| / S.κ b 0) ^ L) ^ 2 := by
      rw [← pow_mul, mul_comm]; exact pow_le_pow_of_le_one (by positivity) (S.ratio_le_one hb 1) hN1
    have c3 := pow_le_pow_left₀ (add_nonneg ka0 ka1) Ka 2
    linarith [mul_nonneg ka0 ka1]
  have U2 : (|S.κ (2 * b) 1| / S.κ (2 * b) 0) ^ N + rest 0 1 (fun a => (|S.κ (2 * b) a| / S.κ (2 * b) 0) ^ N) ≤ n.kb := by
    have c1 := rest_mono (i₀ := 0) (i₁ := 1) (S.summable_ratio h2b hN (S.κ (2 * b) 0)) (S.summable_ratio h2b hL2 _)
      fun a _ _ => pow_le_pow_of_le_one (by positivity) (S.ratio_le_one h2b a) hN1
    have c2 := pow_le_pow_of_le_one (by positivity) (S.ratio_le_one h2b 1) hN1
    linarith
  obtain ⟨R, hZ, hR⟩ := S.Z_signed hb hN hα
  obtain ⟨R', hZ', hR'⟩ := S.Z_signed h2b hN hβ
  rw [div_self hα.ne', one_pow] at hZ
  rw [div_self hβ.ne', one_pow] at hZ'
  have a1 : |(S.κ b 1 / S.κ b 0) ^ N| = (|S.κ b 1| / S.κ b 0) ^ N := by rw [abs_pow, abs_div, abs_of_pos hα]
  have a2 : |(S.κ (2 * b) 1 / S.κ (2 * b) 0) ^ N| = (|S.κ (2 * b) 1| / S.κ (2 * b) 0) ^ N := by
    rw [abs_pow, abs_div, abs_of_pos hβ]
  have V1 : S.Z b N ≤ S.κ b 0 ^ N * (1 + n.ka ^ 2) := by
    rw [hZ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [le_abs_self ((S.κ b 1 / S.κ b 0) ^ N), le_abs_self R]
  have V2 : S.κ (2 * b) 0 ^ N * (1 - n.kb) ≤ S.Z (2 * b) N := by
    rw [hZ']; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [neg_abs_le ((S.κ (2 * b) 1 / S.κ (2 * b) 0) ^ N), neg_abs_le R']
  -- the two largest eigenvalues at b and 2b
  have W1 : n.h ≤ (S.κ (2 * b) 0 / S.κ b 0 ^ 2) ^ (2 * L) := by
    have c1 := S.top_pow_le hb hL2 e2L
    have c2 := pow_le_pow_left₀ (by positivity) c1 2
    have c3 := (mul_le_mul_of_nonneg_left c2 hq1).trans D2
    have c4 : S.Z (2 * b) (2 * L) ≤ S.κ (2 * b) 0 ^ (2 * L) * (1 + n.kb) := by
      rw [S.Z_ratio h2b hL2 e2L hβ, tsum_split (S.summable_ratio h2b hL2 _) (show (0 : ℕ) ≠ 1 by decide),
        S.ratio_zero h2b, one_pow]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have kb0 : 0 ≤ n.kb := le_trans (add_nonneg (by positivity) (rest_nonneg fun a _ _ => by positivity)) Kb
    have hαN : 0 < (S.κ b 0 ^ 2) ^ (2 * L) := by positivity
    rw [div_pow, le_div_iff₀ hαN]
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 + n.kb by linarith)
    have c5 := mul_le_mul_of_nonneg_right n.hh hαN.le
    have c6 : (S.κ b 0 ^ 2) ^ (2 * L) = (S.κ b 0 ^ (2 * L)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [c6] at c5 ⊢
    linarith
  have hx0 : 0 ≤ S.κ (2 * b) 0 / S.κ b 0 ^ 2 := by positivity
  have hx1 : S.κ (2 * b) 0 / S.κ b 0 ^ 2 ≤ 1 := (div_le_one hα2).2 (S.top_two_le hb)
  have W2 : n.h ^ 2 ≤ (S.κ (2 * b) 0 / S.κ b 0 ^ 2) ^ N := by
    refine (pow_le_pow_left₀ n.h0.le W1 2).trans ?_
    rw [← pow_mul]; exact pow_le_pow_of_le_one hx0 hx1 (by omega)
  have W3 : n.h ^ 2 * (S.κ b 0 ^ N) ^ 2 ≤ S.κ (2 * b) 0 ^ N := by
    rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul, mul_comm 2 N, pow_mul] at W2; exact W2
  have hkb : 0 < 1 - n.kb := by linarith [n.kb1]
  have pos2 : 0 < S.Z (2 * b) N := lt_of_lt_of_le (mul_pos (pow_pos hβ N) hkb) V2
  have pos1 : 0 < S.Z b N := by
    refine (S.Z_nonneg b N).lt_of_ne fun h => ?_
    have := S.Z_two_le hb hN
    rw [← h] at this; norm_num at this; linarith
  have T : (1 - (1 - n.τ)) * S.Z b N ^ 2 ≤ S.Z (2 * b) N := by
    have hk : 0 < (1 + n.ka ^ 2) ^ 2 := by positivity
    have c1 := pow_le_pow_left₀ pos1.le V1 2
    have hq : 0 ≤ (S.κ b 0 ^ N) ^ 2 := sq_nonneg _
    have c2 : n.τ * (1 + n.ka ^ 2) ^ 2 * (S.κ b 0 ^ N) ^ 2 ≤ S.Z (2 * b) N := by
      have d1 := mul_le_mul_of_nonneg_right n.hτ hq
      have d2 := mul_le_mul_of_nonneg_right W3 hkb.le
      linarith
    by_cases hτ0 : 0 ≤ n.τ
    · have := mul_le_mul_of_nonneg_left c1 hτ0
      rw [mul_pow] at this
      linarith
    · push Not at hτ0
      have := mul_nonneg (neg_pos.2 hτ0).le (sq_nonneg (S.Z b N))
      linarith
  exact (level_one hb hN pos1 T n.hr n.r2).2 g Γ hg n.hΓ

/-- Data with the numbers `p`, `q` give the gap `g/b` for every ring from `2L` on, if `exp g ≤ Γ`. -/
def OneGood (p q Γ : ℝ) : Prop :=
  ∀ (S : RingSystem) (L : ℕ) (b g : ℝ), Even L → 2 ≤ L → 0 < b → Real.exp g ≤ Γ → OneData S L b p q →
    ∀ N, 2 * L ≤ N → OneLevel S N (g / b)

theorem exp_double {g Γ : ℝ} (h : Real.exp g ≤ Γ) : Real.exp (2 * g) ≤ Γ ^ 2 := by
  have : Real.exp (2 * g) = Real.exp g ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]; exact pow_le_pow_left₀ (Real.exp_pos g).le h 2

theorem OneData.mono {P Q : ℝ} (h : OneData S L b p q) (h1 : p ≤ P) (h2 : q ≤ Q) : OneData S L b P Q where
  length := (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans h.length
  temperature := (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans h.temperature

theorem OneRow.good (n : OneRow p q p' q' Γ) {Γ' : ℝ} (hΓ' : Γ ^ 2 ≤ Γ') (h : OneGood p' q' Γ') : OneGood p q Γ := by
  intro S L b g he hL hb hg D N hN
  obtain ⟨h1, h2⟩ := one_step hb hL he D n
  rcases le_total N (4 * L) with h3 | h3
  · exact h2 g hg N hN h3
  · have := h S (2 * L) (2 * b) (2 * g) (even_two_mul L) (by omega) (by linarith) ((exp_double hg).trans hΓ')
      h1 N (by omega)
    rwa [mul_div_mul_left _ _ two_ne_zero] at this

end TwoLevel
