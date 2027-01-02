import TwoLevel.Close
import TwoLevel.BoxA1
import TwoLevel.BoxA2
import TwoLevel.BoxA3

/-! Lemma 6 for the box 21 / 5000: the rows one after the other, then Lemma 5. -/

namespace TwoLevel

theorem good_a9 : Good (41671 / 5000000000000000) (327 / 39062500000000) (13769 / 100000000000000) (55077 / 100000000000000) (10033 / 100000000000000) (428452) (64) :=
  (good_close (m := 7 / 12500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem good_a8 : Good (76907 / 1000000000000) (7721 / 100000000000) (12883 / 10000000000) (51533 / 10000000000) (45543 / 50000000000000) (327281 / 500) (32) :=
  a8.good (Γ' := 428452) (by norm_num)
    (by rw [show (2 : ℝ) * (32) = 64 by norm_num]; exact good_a9)

theorem good_a7 : Good (69739 / 10000000000) (1749 / 250000000) (6227 / 50000000) (49817 / 100000000) (6433 / 100000000000) (63961 / 2500) (16) :=
  a7.good (Γ' := 327281 / 500) (by norm_num)
    (by rw [show (2 : ℝ) * (16) = 32 by norm_num]; exact good_a8)

theorem good_a6 : Good (14773 / 250000000) (14811 / 250000000) (2389 / 2000000) (5973 / 1250000) (12647 / 25000000000) (50581 / 10000) (8) :=
  a6.good (Γ' := 63961 / 2500) (by norm_num)
    (by rw [show (2 : ℝ) * (8) = 16 by norm_num]; exact good_a7)

theorem good_a5 : Good (3059 / 20000000) (15329 / 100000000) (34771 / 10000000) (1739 / 125000) (13573 / 10000000000) (112451 / 50000) (4) :=
  a5.good (Γ' := 50581 / 10000) (by norm_num)
    (by rw [show (2 : ℝ) * (4) = 8 by norm_num]; exact good_a6)

theorem good_a4 : Good (22919 / 100000000) (22973 / 100000000) (27853 / 5000000) (22291 / 1000000) (2293 / 1000000000) (149967 / 100000) (2) :=
  a4.good (Γ' := 112451 / 50000) (by norm_num)
    (by rw [show (2 : ℝ) * (2) = 4 by norm_num]; exact good_a5)

theorem good_a3 : Good (28319 / 100000000) (14223 / 50000000) (67707 / 10000000) (3387 / 125000) (27579 / 5000000000) (122461 / 100000) (1) :=
  a3.good (Γ' := 149967 / 100000) (by norm_num)
    (by rw [show (2 : ℝ) * (1) = 2 by norm_num]; exact good_a4)

theorem good_a2 : Good (21311 / 50000000) (5491 / 12500000) (72053 / 10000000) (28849 / 1000000) (64367 / 1000000000) (55331 / 50000) (1 / 2) :=
  a2.good (Γ' := 122461 / 100000) (by norm_num)
    (by rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact good_a3)

theorem good_a1 : Good (1629 / 1250000) (7097 / 5000000) (6383 / 1000000) (3209 / 125000) (3183 / 4000000) (26299 / 25000) (1 / 4) :=
  a1.good (Γ' := 55331 / 50000) (by norm_num)
    (by rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]; exact good_a2)

theorem good_a0 : Good (21 / 5000) (21 / 5000) (21 / 5000) (21 / 5000) (21 / 5000) (20513 / 20000) (1 / 8) :=
  a0.good (Γ' := 26299 / 25000) (by norm_num)
    (by rw [show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num]; exact good_a1)

end TwoLevel
