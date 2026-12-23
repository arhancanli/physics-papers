/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4W2a
import PT4W2b

/-! q = 7, density window 0.56 to 0.595 at w = 1.1245 (generated file). -/

open Finset Function

namespace Potts

theorem n7_2_2100 : chk (P8F c7_2 T7_2) 6 3 2 [2, 1, 0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32100)
  interval_cases c
  · exact n7_2_02100
  · exact n7_2_12100
  · exact n7_2_22100
theorem n7_2_100 : chk (P8F c7_2 T7_2) 6 4 1 [1, 0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_2100)
  interval_cases c
  · exact n7_2_0100
  · exact n7_2_1100
theorem n7_2_00 : chk (P8F c7_2 T7_2) 6 5 0 [0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_100)
  interval_cases c
  · exact n7_2_000
theorem n7_2_2010 : chk (P8F c7_2 T7_2) 6 3 2 [2, 0, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32010)
  interval_cases c
  · exact n7_2_02010
  · exact n7_2_12010
  · exact n7_2_22010
theorem n7_2_010 : chk (P8F c7_2 T7_2) 6 4 1 [0, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_2010)
  interval_cases c
  · exact n7_2_0010
  · exact n7_2_1010
theorem n7_2_2110 : chk (P8F c7_2 T7_2) 6 3 2 [2, 1, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32110)
  interval_cases c
  · exact n7_2_02110
  · exact n7_2_12110
  · exact n7_2_22110
theorem n7_2_110 : chk (P8F c7_2 T7_2) 6 4 1 [1, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_2110)
  interval_cases c
  · exact n7_2_0110
  · exact n7_2_1110
theorem n7_2_0210 : chk (P8F c7_2 T7_2) 6 3 2 [0, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_30210)
  interval_cases c
  · exact n7_2_00210
  · exact n7_2_10210
  · exact n7_2_20210
theorem n7_2_1210 : chk (P8F c7_2 T7_2) 6 3 2 [1, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_31210)
  interval_cases c
  · exact n7_2_01210
  · exact n7_2_11210
  · exact n7_2_21210
theorem n7_2_2210 : chk (P8F c7_2 T7_2) 6 3 2 [2, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32210)
  interval_cases c
  · exact n7_2_02210
  · exact n7_2_12210
  · exact n7_2_22210
theorem n7_2_3210 : chk (P8F c7_2 T7_2) 6 3 3 [3, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_43210)
  interval_cases c
  · exact n7_2_03210
  · exact n7_2_13210
  · exact n7_2_23210
  · exact n7_2_33210
theorem n7_2_210 : chk (P8F c7_2 T7_2) 6 4 2 [2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_3210)
  interval_cases c
  · exact n7_2_0210
  · exact n7_2_1210
  · exact n7_2_2210
theorem n7_2_10 : chk (P8F c7_2 T7_2) 6 5 1 [1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_210)
  interval_cases c
  · exact n7_2_010
  · exact n7_2_110
theorem n7_2_0 : chk (P8F c7_2 T7_2) 6 6 0 [0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_10)
  interval_cases c
  · exact n7_2_00
theorem n7_2_2001 : chk (P8F c7_2 T7_2) 6 3 2 [2, 0, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32001)
  interval_cases c
  · exact n7_2_02001
  · exact n7_2_12001
  · exact n7_2_22001
theorem n7_2_001 : chk (P8F c7_2 T7_2) 6 4 1 [0, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_2001)
  interval_cases c
  · exact n7_2_0001
  · exact n7_2_1001
theorem n7_2_2101 : chk (P8F c7_2 T7_2) 6 3 2 [2, 1, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32101)
  interval_cases c
  · exact n7_2_02101
  · exact n7_2_12101
  · exact n7_2_22101
theorem n7_2_101 : chk (P8F c7_2 T7_2) 6 4 1 [1, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_2101)
  interval_cases c
  · exact n7_2_0101
  · exact n7_2_1101
theorem n7_2_0201 : chk (P8F c7_2 T7_2) 6 3 2 [0, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_30201)
  interval_cases c
  · exact n7_2_00201
  · exact n7_2_10201
  · exact n7_2_20201
theorem n7_2_1201 : chk (P8F c7_2 T7_2) 6 3 2 [1, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_31201)
  interval_cases c
  · exact n7_2_01201
  · exact n7_2_11201
  · exact n7_2_21201
theorem n7_2_2201 : chk (P8F c7_2 T7_2) 6 3 2 [2, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32201)
  interval_cases c
  · exact n7_2_02201
  · exact n7_2_12201
  · exact n7_2_22201
theorem n7_2_3201 : chk (P8F c7_2 T7_2) 6 3 3 [3, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_43201)
  interval_cases c
  · exact n7_2_03201
  · exact n7_2_13201
  · exact n7_2_23201
  · exact n7_2_33201
theorem n7_2_201 : chk (P8F c7_2 T7_2) 6 4 2 [2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_3201)
  interval_cases c
  · exact n7_2_0201
  · exact n7_2_1201
  · exact n7_2_2201
theorem n7_2_01 : chk (P8F c7_2 T7_2) 6 5 1 [0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_201)
  interval_cases c
  · exact n7_2_001
  · exact n7_2_101
theorem n7_2_2011 : chk (P8F c7_2 T7_2) 6 3 2 [2, 0, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32011)
  interval_cases c
  · exact n7_2_02011
  · exact n7_2_12011
  · exact n7_2_22011
theorem n7_2_011 : chk (P8F c7_2 T7_2) 6 4 1 [0, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_2011)
  interval_cases c
  · exact n7_2_0011
  · exact n7_2_1011
theorem n7_2_2111 : chk (P8F c7_2 T7_2) 6 3 2 [2, 1, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32111)
  interval_cases c
  · exact n7_2_02111
  · exact n7_2_12111
  · exact n7_2_22111
theorem n7_2_111 : chk (P8F c7_2 T7_2) 6 4 1 [1, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_2111)
  interval_cases c
  · exact n7_2_0111
  · exact n7_2_1111
theorem n7_2_0211 : chk (P8F c7_2 T7_2) 6 3 2 [0, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_30211)
  interval_cases c
  · exact n7_2_00211
  · exact n7_2_10211
  · exact n7_2_20211
theorem n7_2_1211 : chk (P8F c7_2 T7_2) 6 3 2 [1, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_31211)
  interval_cases c
  · exact n7_2_01211
  · exact n7_2_11211
  · exact n7_2_21211
theorem n7_2_2211 : chk (P8F c7_2 T7_2) 6 3 2 [2, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32211)
  interval_cases c
  · exact n7_2_02211
  · exact n7_2_12211
  · exact n7_2_22211
theorem n7_2_3211 : chk (P8F c7_2 T7_2) 6 3 3 [3, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_43211)
  interval_cases c
  · exact n7_2_03211
  · exact n7_2_13211
  · exact n7_2_23211
  · exact n7_2_33211
theorem n7_2_211 : chk (P8F c7_2 T7_2) 6 4 2 [2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_3211)
  interval_cases c
  · exact n7_2_0211
  · exact n7_2_1211
  · exact n7_2_2211
theorem n7_2_11 : chk (P8F c7_2 T7_2) 6 5 1 [1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_211)
  interval_cases c
  · exact n7_2_011
  · exact n7_2_111
theorem n7_2_0021 : chk (P8F c7_2 T7_2) 6 3 2 [0, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_30021)
  interval_cases c
  · exact n7_2_00021
  · exact n7_2_10021
  · exact n7_2_20021
theorem n7_2_1021 : chk (P8F c7_2 T7_2) 6 3 2 [1, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_31021)
  interval_cases c
  · exact n7_2_01021
  · exact n7_2_11021
  · exact n7_2_21021
theorem n7_2_2021 : chk (P8F c7_2 T7_2) 6 3 2 [2, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32021)
  interval_cases c
  · exact n7_2_02021
  · exact n7_2_12021
  · exact n7_2_22021
theorem n7_2_3021 : chk (P8F c7_2 T7_2) 6 3 3 [3, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_43021)
  interval_cases c
  · exact n7_2_03021
  · exact n7_2_13021
  · exact n7_2_23021
  · exact n7_2_33021
theorem n7_2_021 : chk (P8F c7_2 T7_2) 6 4 2 [0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_3021)
  interval_cases c
  · exact n7_2_0021
  · exact n7_2_1021
  · exact n7_2_2021
theorem n7_2_0121 : chk (P8F c7_2 T7_2) 6 3 2 [0, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_30121)
  interval_cases c
  · exact n7_2_00121
  · exact n7_2_10121
  · exact n7_2_20121
theorem n7_2_1121 : chk (P8F c7_2 T7_2) 6 3 2 [1, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_31121)
  interval_cases c
  · exact n7_2_01121
  · exact n7_2_11121
  · exact n7_2_21121
theorem n7_2_2121 : chk (P8F c7_2 T7_2) 6 3 2 [2, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32121)
  interval_cases c
  · exact n7_2_02121
  · exact n7_2_12121
  · exact n7_2_22121
theorem n7_2_3121 : chk (P8F c7_2 T7_2) 6 3 3 [3, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_43121)
  interval_cases c
  · exact n7_2_03121
  · exact n7_2_13121
  · exact n7_2_23121
  · exact n7_2_33121
theorem n7_2_121 : chk (P8F c7_2 T7_2) 6 4 2 [1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_3121)
  interval_cases c
  · exact n7_2_0121
  · exact n7_2_1121
  · exact n7_2_2121
theorem n7_2_0221 : chk (P8F c7_2 T7_2) 6 3 2 [0, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_30221)
  interval_cases c
  · exact n7_2_00221
  · exact n7_2_10221
  · exact n7_2_20221
theorem n7_2_1221 : chk (P8F c7_2 T7_2) 6 3 2 [1, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_31221)
  interval_cases c
  · exact n7_2_01221
  · exact n7_2_11221
  · exact n7_2_21221
theorem n7_2_2221 : chk (P8F c7_2 T7_2) 6 3 2 [2, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_32221)
  interval_cases c
  · exact n7_2_02221
  · exact n7_2_12221
  · exact n7_2_22221
theorem n7_2_3221 : chk (P8F c7_2 T7_2) 6 3 3 [3, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_43221)
  interval_cases c
  · exact n7_2_03221
  · exact n7_2_13221
  · exact n7_2_23221
  · exact n7_2_33221
theorem n7_2_221 : chk (P8F c7_2 T7_2) 6 4 2 [2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_3221)
  interval_cases c
  · exact n7_2_0221
  · exact n7_2_1221
  · exact n7_2_2221
theorem n7_2_0321 : chk (P8F c7_2 T7_2) 6 3 3 [0, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_40321)
  interval_cases c
  · exact n7_2_00321
  · exact n7_2_10321
  · exact n7_2_20321
  · exact n7_2_30321
theorem n7_2_1321 : chk (P8F c7_2 T7_2) 6 3 3 [1, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_41321)
  interval_cases c
  · exact n7_2_01321
  · exact n7_2_11321
  · exact n7_2_21321
  · exact n7_2_31321
theorem n7_2_2321 : chk (P8F c7_2 T7_2) 6 3 3 [2, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_42321)
  interval_cases c
  · exact n7_2_02321
  · exact n7_2_12321
  · exact n7_2_22321
  · exact n7_2_32321
theorem n7_2_3321 : chk (P8F c7_2 T7_2) 6 3 3 [3, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_43321)
  interval_cases c
  · exact n7_2_03321
  · exact n7_2_13321
  · exact n7_2_23321
  · exact n7_2_33321
theorem n7_2_4321 : chk (P8F c7_2 T7_2) 6 3 4 [4, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_54321)
  interval_cases c
  · exact n7_2_04321
  · exact n7_2_14321
  · exact n7_2_24321
  · exact n7_2_34321
  · exact n7_2_44321
theorem n7_2_321 : chk (P8F c7_2 T7_2) 6 4 3 [3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_4321)
  interval_cases c
  · exact n7_2_0321
  · exact n7_2_1321
  · exact n7_2_2321
  · exact n7_2_3321
theorem n7_2_21 : chk (P8F c7_2 T7_2) 6 5 2 [2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_321)
  interval_cases c
  · exact n7_2_021
  · exact n7_2_121
  · exact n7_2_221
theorem n7_2_1 : chk (P8F c7_2 T7_2) 6 6 1 [1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_21)
  interval_cases c
  · exact n7_2_01
  · exact n7_2_11
theorem n7_2_top : chk (P8F c7_2 T7_2) 6 7 0 [] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_2_1)
  interval_cases c
  · exact n7_2_0

theorem win7_2 {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure (6 + 1) p) (hθ : IsDensity p θ) {β : ℝ} (hβ : 0 < β) (hw : Real.exp β - 1 = (2249 / 2000)) :
    ¬ ((14 / 25) ≤ θ β ∧ θ β ≤ (119 / 200)) := by
  refine window (m := 6) (a := (16817 / 25000)) (l := (29103 / 50000)) (by norm_num) c7_2 (ms8 T7_2) (ms8_sym T7_2) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ (by decide) (chk_fast n7_2_top) ?_ ?_ hp hθ hβ hw
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := (2194069 - 1 / 1000) / 1000000 / (1 + (2249 / 2000))) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)).trans (by norm_num [c7_2])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_2])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := (2163107 - 1 / 1000) / 1000000 / (1 + (2249 / 2000))) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)).trans (by norm_num [c7_2])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_2])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_2])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := 411760683 / 500000000) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by positivity)).trans_lt (by norm_num [c7_2])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := 823509817 / 1000000000) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by positivity)).trans_lt (by norm_num [c7_2])

end Potts
