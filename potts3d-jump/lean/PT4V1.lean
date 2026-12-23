/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4W1a
import PT4W1b

/-! q = 7, density window 0.5298 to 0.56 at w = 1.1245 (generated file). -/

open Finset Function

namespace Potts

theorem n7_1_2100 : chk (P8F c7_1 T7_1) 6 3 2 [2, 1, 0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32100)
  interval_cases c
  · exact n7_1_02100
  · exact n7_1_12100
  · exact n7_1_22100
theorem n7_1_100 : chk (P8F c7_1 T7_1) 6 4 1 [1, 0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_2100)
  interval_cases c
  · exact n7_1_0100
  · exact n7_1_1100
theorem n7_1_00 : chk (P8F c7_1 T7_1) 6 5 0 [0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_100)
  interval_cases c
  · exact n7_1_000
theorem n7_1_2010 : chk (P8F c7_1 T7_1) 6 3 2 [2, 0, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32010)
  interval_cases c
  · exact n7_1_02010
  · exact n7_1_12010
  · exact n7_1_22010
theorem n7_1_010 : chk (P8F c7_1 T7_1) 6 4 1 [0, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_2010)
  interval_cases c
  · exact n7_1_0010
  · exact n7_1_1010
theorem n7_1_2110 : chk (P8F c7_1 T7_1) 6 3 2 [2, 1, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32110)
  interval_cases c
  · exact n7_1_02110
  · exact n7_1_12110
  · exact n7_1_22110
theorem n7_1_110 : chk (P8F c7_1 T7_1) 6 4 1 [1, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_2110)
  interval_cases c
  · exact n7_1_0110
  · exact n7_1_1110
theorem n7_1_0210 : chk (P8F c7_1 T7_1) 6 3 2 [0, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_30210)
  interval_cases c
  · exact n7_1_00210
  · exact n7_1_10210
  · exact n7_1_20210
theorem n7_1_1210 : chk (P8F c7_1 T7_1) 6 3 2 [1, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_31210)
  interval_cases c
  · exact n7_1_01210
  · exact n7_1_11210
  · exact n7_1_21210
theorem n7_1_2210 : chk (P8F c7_1 T7_1) 6 3 2 [2, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32210)
  interval_cases c
  · exact n7_1_02210
  · exact n7_1_12210
  · exact n7_1_22210
theorem n7_1_3210 : chk (P8F c7_1 T7_1) 6 3 3 [3, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_43210)
  interval_cases c
  · exact n7_1_03210
  · exact n7_1_13210
  · exact n7_1_23210
  · exact n7_1_33210
theorem n7_1_210 : chk (P8F c7_1 T7_1) 6 4 2 [2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_3210)
  interval_cases c
  · exact n7_1_0210
  · exact n7_1_1210
  · exact n7_1_2210
theorem n7_1_10 : chk (P8F c7_1 T7_1) 6 5 1 [1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_210)
  interval_cases c
  · exact n7_1_010
  · exact n7_1_110
theorem n7_1_0 : chk (P8F c7_1 T7_1) 6 6 0 [0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_10)
  interval_cases c
  · exact n7_1_00
theorem n7_1_2001 : chk (P8F c7_1 T7_1) 6 3 2 [2, 0, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32001)
  interval_cases c
  · exact n7_1_02001
  · exact n7_1_12001
  · exact n7_1_22001
theorem n7_1_001 : chk (P8F c7_1 T7_1) 6 4 1 [0, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_2001)
  interval_cases c
  · exact n7_1_0001
  · exact n7_1_1001
theorem n7_1_2101 : chk (P8F c7_1 T7_1) 6 3 2 [2, 1, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32101)
  interval_cases c
  · exact n7_1_02101
  · exact n7_1_12101
  · exact n7_1_22101
theorem n7_1_101 : chk (P8F c7_1 T7_1) 6 4 1 [1, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_2101)
  interval_cases c
  · exact n7_1_0101
  · exact n7_1_1101
theorem n7_1_0201 : chk (P8F c7_1 T7_1) 6 3 2 [0, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_30201)
  interval_cases c
  · exact n7_1_00201
  · exact n7_1_10201
  · exact n7_1_20201
theorem n7_1_1201 : chk (P8F c7_1 T7_1) 6 3 2 [1, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_31201)
  interval_cases c
  · exact n7_1_01201
  · exact n7_1_11201
  · exact n7_1_21201
theorem n7_1_2201 : chk (P8F c7_1 T7_1) 6 3 2 [2, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32201)
  interval_cases c
  · exact n7_1_02201
  · exact n7_1_12201
  · exact n7_1_22201
theorem n7_1_3201 : chk (P8F c7_1 T7_1) 6 3 3 [3, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_43201)
  interval_cases c
  · exact n7_1_03201
  · exact n7_1_13201
  · exact n7_1_23201
  · exact n7_1_33201
theorem n7_1_201 : chk (P8F c7_1 T7_1) 6 4 2 [2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_3201)
  interval_cases c
  · exact n7_1_0201
  · exact n7_1_1201
  · exact n7_1_2201
theorem n7_1_01 : chk (P8F c7_1 T7_1) 6 5 1 [0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_201)
  interval_cases c
  · exact n7_1_001
  · exact n7_1_101
theorem n7_1_2011 : chk (P8F c7_1 T7_1) 6 3 2 [2, 0, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32011)
  interval_cases c
  · exact n7_1_02011
  · exact n7_1_12011
  · exact n7_1_22011
theorem n7_1_011 : chk (P8F c7_1 T7_1) 6 4 1 [0, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_2011)
  interval_cases c
  · exact n7_1_0011
  · exact n7_1_1011
theorem n7_1_2111 : chk (P8F c7_1 T7_1) 6 3 2 [2, 1, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32111)
  interval_cases c
  · exact n7_1_02111
  · exact n7_1_12111
  · exact n7_1_22111
theorem n7_1_111 : chk (P8F c7_1 T7_1) 6 4 1 [1, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_2111)
  interval_cases c
  · exact n7_1_0111
  · exact n7_1_1111
theorem n7_1_0211 : chk (P8F c7_1 T7_1) 6 3 2 [0, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_30211)
  interval_cases c
  · exact n7_1_00211
  · exact n7_1_10211
  · exact n7_1_20211
theorem n7_1_1211 : chk (P8F c7_1 T7_1) 6 3 2 [1, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_31211)
  interval_cases c
  · exact n7_1_01211
  · exact n7_1_11211
  · exact n7_1_21211
theorem n7_1_2211 : chk (P8F c7_1 T7_1) 6 3 2 [2, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32211)
  interval_cases c
  · exact n7_1_02211
  · exact n7_1_12211
  · exact n7_1_22211
theorem n7_1_3211 : chk (P8F c7_1 T7_1) 6 3 3 [3, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_43211)
  interval_cases c
  · exact n7_1_03211
  · exact n7_1_13211
  · exact n7_1_23211
  · exact n7_1_33211
theorem n7_1_211 : chk (P8F c7_1 T7_1) 6 4 2 [2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_3211)
  interval_cases c
  · exact n7_1_0211
  · exact n7_1_1211
  · exact n7_1_2211
theorem n7_1_11 : chk (P8F c7_1 T7_1) 6 5 1 [1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_211)
  interval_cases c
  · exact n7_1_011
  · exact n7_1_111
theorem n7_1_0021 : chk (P8F c7_1 T7_1) 6 3 2 [0, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_30021)
  interval_cases c
  · exact n7_1_00021
  · exact n7_1_10021
  · exact n7_1_20021
theorem n7_1_1021 : chk (P8F c7_1 T7_1) 6 3 2 [1, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_31021)
  interval_cases c
  · exact n7_1_01021
  · exact n7_1_11021
  · exact n7_1_21021
theorem n7_1_2021 : chk (P8F c7_1 T7_1) 6 3 2 [2, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32021)
  interval_cases c
  · exact n7_1_02021
  · exact n7_1_12021
  · exact n7_1_22021
theorem n7_1_3021 : chk (P8F c7_1 T7_1) 6 3 3 [3, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_43021)
  interval_cases c
  · exact n7_1_03021
  · exact n7_1_13021
  · exact n7_1_23021
  · exact n7_1_33021
theorem n7_1_021 : chk (P8F c7_1 T7_1) 6 4 2 [0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_3021)
  interval_cases c
  · exact n7_1_0021
  · exact n7_1_1021
  · exact n7_1_2021
theorem n7_1_0121 : chk (P8F c7_1 T7_1) 6 3 2 [0, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_30121)
  interval_cases c
  · exact n7_1_00121
  · exact n7_1_10121
  · exact n7_1_20121
theorem n7_1_1121 : chk (P8F c7_1 T7_1) 6 3 2 [1, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_31121)
  interval_cases c
  · exact n7_1_01121
  · exact n7_1_11121
  · exact n7_1_21121
theorem n7_1_2121 : chk (P8F c7_1 T7_1) 6 3 2 [2, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32121)
  interval_cases c
  · exact n7_1_02121
  · exact n7_1_12121
  · exact n7_1_22121
theorem n7_1_3121 : chk (P8F c7_1 T7_1) 6 3 3 [3, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_43121)
  interval_cases c
  · exact n7_1_03121
  · exact n7_1_13121
  · exact n7_1_23121
  · exact n7_1_33121
theorem n7_1_121 : chk (P8F c7_1 T7_1) 6 4 2 [1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_3121)
  interval_cases c
  · exact n7_1_0121
  · exact n7_1_1121
  · exact n7_1_2121
theorem n7_1_0221 : chk (P8F c7_1 T7_1) 6 3 2 [0, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_30221)
  interval_cases c
  · exact n7_1_00221
  · exact n7_1_10221
  · exact n7_1_20221
theorem n7_1_1221 : chk (P8F c7_1 T7_1) 6 3 2 [1, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_31221)
  interval_cases c
  · exact n7_1_01221
  · exact n7_1_11221
  · exact n7_1_21221
theorem n7_1_2221 : chk (P8F c7_1 T7_1) 6 3 2 [2, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_32221)
  interval_cases c
  · exact n7_1_02221
  · exact n7_1_12221
  · exact n7_1_22221
theorem n7_1_3221 : chk (P8F c7_1 T7_1) 6 3 3 [3, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_43221)
  interval_cases c
  · exact n7_1_03221
  · exact n7_1_13221
  · exact n7_1_23221
  · exact n7_1_33221
theorem n7_1_221 : chk (P8F c7_1 T7_1) 6 4 2 [2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_3221)
  interval_cases c
  · exact n7_1_0221
  · exact n7_1_1221
  · exact n7_1_2221
theorem n7_1_0321 : chk (P8F c7_1 T7_1) 6 3 3 [0, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_40321)
  interval_cases c
  · exact n7_1_00321
  · exact n7_1_10321
  · exact n7_1_20321
  · exact n7_1_30321
theorem n7_1_1321 : chk (P8F c7_1 T7_1) 6 3 3 [1, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_41321)
  interval_cases c
  · exact n7_1_01321
  · exact n7_1_11321
  · exact n7_1_21321
  · exact n7_1_31321
theorem n7_1_2321 : chk (P8F c7_1 T7_1) 6 3 3 [2, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_42321)
  interval_cases c
  · exact n7_1_02321
  · exact n7_1_12321
  · exact n7_1_22321
  · exact n7_1_32321
theorem n7_1_3321 : chk (P8F c7_1 T7_1) 6 3 3 [3, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_43321)
  interval_cases c
  · exact n7_1_03321
  · exact n7_1_13321
  · exact n7_1_23321
  · exact n7_1_33321
theorem n7_1_4321 : chk (P8F c7_1 T7_1) 6 3 4 [4, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_54321)
  interval_cases c
  · exact n7_1_04321
  · exact n7_1_14321
  · exact n7_1_24321
  · exact n7_1_34321
  · exact n7_1_44321
theorem n7_1_321 : chk (P8F c7_1 T7_1) 6 4 3 [3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_4321)
  interval_cases c
  · exact n7_1_0321
  · exact n7_1_1321
  · exact n7_1_2321
  · exact n7_1_3321
theorem n7_1_21 : chk (P8F c7_1 T7_1) 6 5 2 [2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_321)
  interval_cases c
  · exact n7_1_021
  · exact n7_1_121
  · exact n7_1_221
theorem n7_1_1 : chk (P8F c7_1 T7_1) 6 6 1 [1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_21)
  interval_cases c
  · exact n7_1_01
  · exact n7_1_11
theorem n7_1_top : chk (P8F c7_1 T7_1) 6 7 0 [] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_1_1)
  interval_cases c
  · exact n7_1_0

theorem win7_1 {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure (6 + 1) p) (hθ : IsDensity p θ) {β : ℝ} (hβ : 0 < β) (hw : Real.exp β - 1 = (2249 / 2000)) :
    ¬ ((2649 / 5000) ≤ θ β ∧ θ β ≤ (14 / 25)) := by
  refine window (m := 6) (a := (42601 / 50000)) (l := (77409 / 100000)) (by norm_num) c7_1 (ms8 T7_1) (ms8_sym T7_1) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ (by decide) (chk_fast n7_1_top) ?_ ?_ hp hθ hβ hw
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := (2217517 - 1 / 1000) / 1000000 / (1 + (2249 / 2000))) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)).trans (by norm_num [c7_1])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_1])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := (2175997 - 1 / 1000) / 1000000 / (1 + (2249 / 2000))) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)).trans (by norm_num [c7_1])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_1])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_1])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := 791265757 / 1000000000) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by positivity)).trans_lt (by norm_num [c7_1])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := 158212931 / 200000000) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by positivity)).trans_lt (by norm_num [c7_1])

end Potts
