import TwoLevel.Close
import TwoLevel.BoxB1
import TwoLevel.BoxB2

/-! Lemma 6 for the box 3 / 1000: the rows one after the other, then Lemma 5. -/

namespace TwoLevel

theorem good_b5 : Good (11681 / 2000000000000000) (14667 / 2500000000000000) (24083 / 250000000000000) (38533 / 100000000000000) (10033 / 100000000000000) (426266) (4) :=
  (good_close (m := 39 / 100000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem good_b4 : Good (13001 / 200000000000) (653 / 10000000000) (1077 / 1000000000) (43081 / 10000000000) (45543 / 50000000000000) (65289 / 100) (2) :=
  b4.good (Γ' := 426266) (by norm_num)
    (by rw [show (2 : ℝ) * (2) = 4 by norm_num]; exact good_b5)

theorem good_b3 : Good (17127 / 2500000000) (69 / 10000000) (227 / 2000000) (45401 / 100000000) (7757 / 50000000000) (255517 / 10000) (1) :=
  b3.good (Γ' := 65289 / 100) (by norm_num)
    (by rw [show (2 : ℝ) * (1) = 2 by norm_num]; exact good_b4)

theorem good_b2 : Good (42699 / 500000000) (88469 / 1000000000) (5571 / 5000000) (22293 / 5000000) (13637 / 1000000000) (252743 / 50000) (1 / 2) :=
  b2.good (Γ' := 255517 / 10000) (by norm_num)
    (by rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact good_b3)

theorem good_b1 : Good (63757 / 100000000) (4349 / 6250000) (28239 / 10000000) (1419 / 125000) (37697 / 100000000) (22483 / 10000) (1 / 4) :=
  b1.good (Γ' := 252743 / 50000) (by norm_num)
    (by rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]; exact good_b2)

theorem good_b0 : Good (3 / 1000) (3 / 1000) (3 / 1000) (3 / 1000) (3 / 1000) (149943 / 100000) (1 / 8) :=
  b0.good (Γ' := 22483 / 10000) (by norm_num)
    (by rw [show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num]; exact good_b1)

end TwoLevel
