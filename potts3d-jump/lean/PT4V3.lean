/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4W3a
import PT4W3b

/-! q = 7, density window 0.595 to 0.67 at w = 1.1245 (generated file). -/

open Finset Function

namespace Potts

theorem n7_3_2100 : chk (P8F c7_3 T7_3) 6 3 2 [2, 1, 0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32100)
  interval_cases c
  · exact n7_3_02100
  · exact n7_3_12100
  · exact n7_3_22100
theorem n7_3_100 : chk (P8F c7_3 T7_3) 6 4 1 [1, 0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_2100)
  interval_cases c
  · exact n7_3_0100
  · exact n7_3_1100
theorem n7_3_00 : chk (P8F c7_3 T7_3) 6 5 0 [0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_100)
  interval_cases c
  · exact n7_3_000
theorem n7_3_2010 : chk (P8F c7_3 T7_3) 6 3 2 [2, 0, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32010)
  interval_cases c
  · exact n7_3_02010
  · exact n7_3_12010
  · exact n7_3_22010
theorem n7_3_010 : chk (P8F c7_3 T7_3) 6 4 1 [0, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_2010)
  interval_cases c
  · exact n7_3_0010
  · exact n7_3_1010
theorem n7_3_2110 : chk (P8F c7_3 T7_3) 6 3 2 [2, 1, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32110)
  interval_cases c
  · exact n7_3_02110
  · exact n7_3_12110
  · exact n7_3_22110
theorem n7_3_110 : chk (P8F c7_3 T7_3) 6 4 1 [1, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_2110)
  interval_cases c
  · exact n7_3_0110
  · exact n7_3_1110
theorem n7_3_0210 : chk (P8F c7_3 T7_3) 6 3 2 [0, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_30210)
  interval_cases c
  · exact n7_3_00210
  · exact n7_3_10210
  · exact n7_3_20210
theorem n7_3_1210 : chk (P8F c7_3 T7_3) 6 3 2 [1, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_31210)
  interval_cases c
  · exact n7_3_01210
  · exact n7_3_11210
  · exact n7_3_21210
theorem n7_3_2210 : chk (P8F c7_3 T7_3) 6 3 2 [2, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32210)
  interval_cases c
  · exact n7_3_02210
  · exact n7_3_12210
  · exact n7_3_22210
theorem n7_3_3210 : chk (P8F c7_3 T7_3) 6 3 3 [3, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_43210)
  interval_cases c
  · exact n7_3_03210
  · exact n7_3_13210
  · exact n7_3_23210
  · exact n7_3_33210
theorem n7_3_210 : chk (P8F c7_3 T7_3) 6 4 2 [2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_3210)
  interval_cases c
  · exact n7_3_0210
  · exact n7_3_1210
  · exact n7_3_2210
theorem n7_3_10 : chk (P8F c7_3 T7_3) 6 5 1 [1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_210)
  interval_cases c
  · exact n7_3_010
  · exact n7_3_110
theorem n7_3_0 : chk (P8F c7_3 T7_3) 6 6 0 [0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_10)
  interval_cases c
  · exact n7_3_00
theorem n7_3_2001 : chk (P8F c7_3 T7_3) 6 3 2 [2, 0, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32001)
  interval_cases c
  · exact n7_3_02001
  · exact n7_3_12001
  · exact n7_3_22001
theorem n7_3_001 : chk (P8F c7_3 T7_3) 6 4 1 [0, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_2001)
  interval_cases c
  · exact n7_3_0001
  · exact n7_3_1001
theorem n7_3_2101 : chk (P8F c7_3 T7_3) 6 3 2 [2, 1, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32101)
  interval_cases c
  · exact n7_3_02101
  · exact n7_3_12101
  · exact n7_3_22101
theorem n7_3_101 : chk (P8F c7_3 T7_3) 6 4 1 [1, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_2101)
  interval_cases c
  · exact n7_3_0101
  · exact n7_3_1101
theorem n7_3_0201 : chk (P8F c7_3 T7_3) 6 3 2 [0, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_30201)
  interval_cases c
  · exact n7_3_00201
  · exact n7_3_10201
  · exact n7_3_20201
theorem n7_3_1201 : chk (P8F c7_3 T7_3) 6 3 2 [1, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_31201)
  interval_cases c
  · exact n7_3_01201
  · exact n7_3_11201
  · exact n7_3_21201
theorem n7_3_2201 : chk (P8F c7_3 T7_3) 6 3 2 [2, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32201)
  interval_cases c
  · exact n7_3_02201
  · exact n7_3_12201
  · exact n7_3_22201
theorem n7_3_3201 : chk (P8F c7_3 T7_3) 6 3 3 [3, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_43201)
  interval_cases c
  · exact n7_3_03201
  · exact n7_3_13201
  · exact n7_3_23201
  · exact n7_3_33201
theorem n7_3_201 : chk (P8F c7_3 T7_3) 6 4 2 [2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_3201)
  interval_cases c
  · exact n7_3_0201
  · exact n7_3_1201
  · exact n7_3_2201
theorem n7_3_01 : chk (P8F c7_3 T7_3) 6 5 1 [0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_201)
  interval_cases c
  · exact n7_3_001
  · exact n7_3_101
theorem n7_3_2011 : chk (P8F c7_3 T7_3) 6 3 2 [2, 0, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32011)
  interval_cases c
  · exact n7_3_02011
  · exact n7_3_12011
  · exact n7_3_22011
theorem n7_3_011 : chk (P8F c7_3 T7_3) 6 4 1 [0, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_2011)
  interval_cases c
  · exact n7_3_0011
  · exact n7_3_1011
theorem n7_3_2111 : chk (P8F c7_3 T7_3) 6 3 2 [2, 1, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32111)
  interval_cases c
  · exact n7_3_02111
  · exact n7_3_12111
  · exact n7_3_22111
theorem n7_3_111 : chk (P8F c7_3 T7_3) 6 4 1 [1, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_2111)
  interval_cases c
  · exact n7_3_0111
  · exact n7_3_1111
theorem n7_3_0211 : chk (P8F c7_3 T7_3) 6 3 2 [0, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_30211)
  interval_cases c
  · exact n7_3_00211
  · exact n7_3_10211
  · exact n7_3_20211
theorem n7_3_1211 : chk (P8F c7_3 T7_3) 6 3 2 [1, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_31211)
  interval_cases c
  · exact n7_3_01211
  · exact n7_3_11211
  · exact n7_3_21211
theorem n7_3_2211 : chk (P8F c7_3 T7_3) 6 3 2 [2, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32211)
  interval_cases c
  · exact n7_3_02211
  · exact n7_3_12211
  · exact n7_3_22211
theorem n7_3_3211 : chk (P8F c7_3 T7_3) 6 3 3 [3, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_43211)
  interval_cases c
  · exact n7_3_03211
  · exact n7_3_13211
  · exact n7_3_23211
  · exact n7_3_33211
theorem n7_3_211 : chk (P8F c7_3 T7_3) 6 4 2 [2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_3211)
  interval_cases c
  · exact n7_3_0211
  · exact n7_3_1211
  · exact n7_3_2211
theorem n7_3_11 : chk (P8F c7_3 T7_3) 6 5 1 [1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_211)
  interval_cases c
  · exact n7_3_011
  · exact n7_3_111
theorem n7_3_0021 : chk (P8F c7_3 T7_3) 6 3 2 [0, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_30021)
  interval_cases c
  · exact n7_3_00021
  · exact n7_3_10021
  · exact n7_3_20021
theorem n7_3_1021 : chk (P8F c7_3 T7_3) 6 3 2 [1, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_31021)
  interval_cases c
  · exact n7_3_01021
  · exact n7_3_11021
  · exact n7_3_21021
theorem n7_3_2021 : chk (P8F c7_3 T7_3) 6 3 2 [2, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32021)
  interval_cases c
  · exact n7_3_02021
  · exact n7_3_12021
  · exact n7_3_22021
theorem n7_3_3021 : chk (P8F c7_3 T7_3) 6 3 3 [3, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_43021)
  interval_cases c
  · exact n7_3_03021
  · exact n7_3_13021
  · exact n7_3_23021
  · exact n7_3_33021
theorem n7_3_021 : chk (P8F c7_3 T7_3) 6 4 2 [0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_3021)
  interval_cases c
  · exact n7_3_0021
  · exact n7_3_1021
  · exact n7_3_2021
theorem n7_3_0121 : chk (P8F c7_3 T7_3) 6 3 2 [0, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_30121)
  interval_cases c
  · exact n7_3_00121
  · exact n7_3_10121
  · exact n7_3_20121
theorem n7_3_1121 : chk (P8F c7_3 T7_3) 6 3 2 [1, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_31121)
  interval_cases c
  · exact n7_3_01121
  · exact n7_3_11121
  · exact n7_3_21121
theorem n7_3_2121 : chk (P8F c7_3 T7_3) 6 3 2 [2, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32121)
  interval_cases c
  · exact n7_3_02121
  · exact n7_3_12121
  · exact n7_3_22121
theorem n7_3_3121 : chk (P8F c7_3 T7_3) 6 3 3 [3, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_43121)
  interval_cases c
  · exact n7_3_03121
  · exact n7_3_13121
  · exact n7_3_23121
  · exact n7_3_33121
theorem n7_3_121 : chk (P8F c7_3 T7_3) 6 4 2 [1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_3121)
  interval_cases c
  · exact n7_3_0121
  · exact n7_3_1121
  · exact n7_3_2121
theorem n7_3_0221 : chk (P8F c7_3 T7_3) 6 3 2 [0, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_30221)
  interval_cases c
  · exact n7_3_00221
  · exact n7_3_10221
  · exact n7_3_20221
theorem n7_3_1221 : chk (P8F c7_3 T7_3) 6 3 2 [1, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_31221)
  interval_cases c
  · exact n7_3_01221
  · exact n7_3_11221
  · exact n7_3_21221
theorem n7_3_2221 : chk (P8F c7_3 T7_3) 6 3 2 [2, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_32221)
  interval_cases c
  · exact n7_3_02221
  · exact n7_3_12221
  · exact n7_3_22221
theorem n7_3_3221 : chk (P8F c7_3 T7_3) 6 3 3 [3, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_43221)
  interval_cases c
  · exact n7_3_03221
  · exact n7_3_13221
  · exact n7_3_23221
  · exact n7_3_33221
theorem n7_3_221 : chk (P8F c7_3 T7_3) 6 4 2 [2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_3221)
  interval_cases c
  · exact n7_3_0221
  · exact n7_3_1221
  · exact n7_3_2221
theorem n7_3_0321 : chk (P8F c7_3 T7_3) 6 3 3 [0, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_40321)
  interval_cases c
  · exact n7_3_00321
  · exact n7_3_10321
  · exact n7_3_20321
  · exact n7_3_30321
theorem n7_3_1321 : chk (P8F c7_3 T7_3) 6 3 3 [1, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_41321)
  interval_cases c
  · exact n7_3_01321
  · exact n7_3_11321
  · exact n7_3_21321
  · exact n7_3_31321
theorem n7_3_2321 : chk (P8F c7_3 T7_3) 6 3 3 [2, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_42321)
  interval_cases c
  · exact n7_3_02321
  · exact n7_3_12321
  · exact n7_3_22321
  · exact n7_3_32321
theorem n7_3_3321 : chk (P8F c7_3 T7_3) 6 3 3 [3, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_43321)
  interval_cases c
  · exact n7_3_03321
  · exact n7_3_13321
  · exact n7_3_23321
  · exact n7_3_33321
theorem n7_3_4321 : chk (P8F c7_3 T7_3) 6 3 4 [4, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_54321)
  interval_cases c
  · exact n7_3_04321
  · exact n7_3_14321
  · exact n7_3_24321
  · exact n7_3_34321
  · exact n7_3_44321
theorem n7_3_321 : chk (P8F c7_3 T7_3) 6 4 3 [3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_4321)
  interval_cases c
  · exact n7_3_0321
  · exact n7_3_1321
  · exact n7_3_2321
  · exact n7_3_3321
theorem n7_3_21 : chk (P8F c7_3 T7_3) 6 5 2 [2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_321)
  interval_cases c
  · exact n7_3_021
  · exact n7_3_121
  · exact n7_3_221
theorem n7_3_1 : chk (P8F c7_3 T7_3) 6 6 1 [1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_21)
  interval_cases c
  · exact n7_3_01
  · exact n7_3_11
theorem n7_3_top : chk (P8F c7_3 T7_3) 6 7 0 [] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_3_1)
  interval_cases c
  · exact n7_3_0

theorem win7_3 {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure (6 + 1) p) (hθ : IsDensity p θ) {β : ℝ} (hβ : 0 < β) (hw : Real.exp β - 1 = (2249 / 2000)) :
    ¬ ((119 / 200) ≤ θ β ∧ θ β ≤ (67 / 100)) := by
  refine window (m := 6) (a := (9017 / 20000)) (l := (1109 / 3125)) (by norm_num) c7_3 (ms8 T7_3) (ms8_sym T7_3) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ (by decide) (chk_fast n7_3_top) ?_ ?_ hp hθ hβ hw
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := (2166649 - 1 / 1000) / 1000000 / (1 + (2249 / 2000))) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)).trans (by norm_num [c7_3])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_3])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := (2147956 - 1 / 1000) / 1000000 / (1 + (2249 / 2000))) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)).trans (by norm_num [c7_3])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_3])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_3])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := 433542461 / 500000000) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by positivity)).trans_lt (by norm_num [c7_3])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := 216739907 / 250000000) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by positivity)).trans_lt (by norm_num [c7_3])

end Potts
