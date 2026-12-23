/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4W4a
import PT4W4b

/-! q = 7, density window 0.67 to 0.8763 at w = 1.1245 (generated file). -/

open Finset Function

namespace Potts

theorem n7_4_2100 : chk (P8F c7_4 T7_4) 6 3 2 [2, 1, 0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32100)
  interval_cases c
  · exact n7_4_02100
  · exact n7_4_12100
  · exact n7_4_22100
theorem n7_4_100 : chk (P8F c7_4 T7_4) 6 4 1 [1, 0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_2100)
  interval_cases c
  · exact n7_4_0100
  · exact n7_4_1100
theorem n7_4_00 : chk (P8F c7_4 T7_4) 6 5 0 [0, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_100)
  interval_cases c
  · exact n7_4_000
theorem n7_4_2010 : chk (P8F c7_4 T7_4) 6 3 2 [2, 0, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32010)
  interval_cases c
  · exact n7_4_02010
  · exact n7_4_12010
  · exact n7_4_22010
theorem n7_4_010 : chk (P8F c7_4 T7_4) 6 4 1 [0, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_2010)
  interval_cases c
  · exact n7_4_0010
  · exact n7_4_1010
theorem n7_4_2110 : chk (P8F c7_4 T7_4) 6 3 2 [2, 1, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32110)
  interval_cases c
  · exact n7_4_02110
  · exact n7_4_12110
  · exact n7_4_22110
theorem n7_4_110 : chk (P8F c7_4 T7_4) 6 4 1 [1, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_2110)
  interval_cases c
  · exact n7_4_0110
  · exact n7_4_1110
theorem n7_4_0210 : chk (P8F c7_4 T7_4) 6 3 2 [0, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_30210)
  interval_cases c
  · exact n7_4_00210
  · exact n7_4_10210
  · exact n7_4_20210
theorem n7_4_1210 : chk (P8F c7_4 T7_4) 6 3 2 [1, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_31210)
  interval_cases c
  · exact n7_4_01210
  · exact n7_4_11210
  · exact n7_4_21210
theorem n7_4_2210 : chk (P8F c7_4 T7_4) 6 3 2 [2, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32210)
  interval_cases c
  · exact n7_4_02210
  · exact n7_4_12210
  · exact n7_4_22210
theorem n7_4_3210 : chk (P8F c7_4 T7_4) 6 3 3 [3, 2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_43210)
  interval_cases c
  · exact n7_4_03210
  · exact n7_4_13210
  · exact n7_4_23210
  · exact n7_4_33210
theorem n7_4_210 : chk (P8F c7_4 T7_4) 6 4 2 [2, 1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_3210)
  interval_cases c
  · exact n7_4_0210
  · exact n7_4_1210
  · exact n7_4_2210
theorem n7_4_10 : chk (P8F c7_4 T7_4) 6 5 1 [1, 0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_210)
  interval_cases c
  · exact n7_4_010
  · exact n7_4_110
theorem n7_4_0 : chk (P8F c7_4 T7_4) 6 6 0 [0] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_10)
  interval_cases c
  · exact n7_4_00
theorem n7_4_2001 : chk (P8F c7_4 T7_4) 6 3 2 [2, 0, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32001)
  interval_cases c
  · exact n7_4_02001
  · exact n7_4_12001
  · exact n7_4_22001
theorem n7_4_001 : chk (P8F c7_4 T7_4) 6 4 1 [0, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_2001)
  interval_cases c
  · exact n7_4_0001
  · exact n7_4_1001
theorem n7_4_2101 : chk (P8F c7_4 T7_4) 6 3 2 [2, 1, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32101)
  interval_cases c
  · exact n7_4_02101
  · exact n7_4_12101
  · exact n7_4_22101
theorem n7_4_101 : chk (P8F c7_4 T7_4) 6 4 1 [1, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_2101)
  interval_cases c
  · exact n7_4_0101
  · exact n7_4_1101
theorem n7_4_0201 : chk (P8F c7_4 T7_4) 6 3 2 [0, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_30201)
  interval_cases c
  · exact n7_4_00201
  · exact n7_4_10201
  · exact n7_4_20201
theorem n7_4_1201 : chk (P8F c7_4 T7_4) 6 3 2 [1, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_31201)
  interval_cases c
  · exact n7_4_01201
  · exact n7_4_11201
  · exact n7_4_21201
theorem n7_4_2201 : chk (P8F c7_4 T7_4) 6 3 2 [2, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32201)
  interval_cases c
  · exact n7_4_02201
  · exact n7_4_12201
  · exact n7_4_22201
theorem n7_4_3201 : chk (P8F c7_4 T7_4) 6 3 3 [3, 2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_43201)
  interval_cases c
  · exact n7_4_03201
  · exact n7_4_13201
  · exact n7_4_23201
  · exact n7_4_33201
theorem n7_4_201 : chk (P8F c7_4 T7_4) 6 4 2 [2, 0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_3201)
  interval_cases c
  · exact n7_4_0201
  · exact n7_4_1201
  · exact n7_4_2201
theorem n7_4_01 : chk (P8F c7_4 T7_4) 6 5 1 [0, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_201)
  interval_cases c
  · exact n7_4_001
  · exact n7_4_101
theorem n7_4_2011 : chk (P8F c7_4 T7_4) 6 3 2 [2, 0, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32011)
  interval_cases c
  · exact n7_4_02011
  · exact n7_4_12011
  · exact n7_4_22011
theorem n7_4_011 : chk (P8F c7_4 T7_4) 6 4 1 [0, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_2011)
  interval_cases c
  · exact n7_4_0011
  · exact n7_4_1011
theorem n7_4_2111 : chk (P8F c7_4 T7_4) 6 3 2 [2, 1, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32111)
  interval_cases c
  · exact n7_4_02111
  · exact n7_4_12111
  · exact n7_4_22111
theorem n7_4_111 : chk (P8F c7_4 T7_4) 6 4 1 [1, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_2111)
  interval_cases c
  · exact n7_4_0111
  · exact n7_4_1111
theorem n7_4_0211 : chk (P8F c7_4 T7_4) 6 3 2 [0, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_30211)
  interval_cases c
  · exact n7_4_00211
  · exact n7_4_10211
  · exact n7_4_20211
theorem n7_4_1211 : chk (P8F c7_4 T7_4) 6 3 2 [1, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_31211)
  interval_cases c
  · exact n7_4_01211
  · exact n7_4_11211
  · exact n7_4_21211
theorem n7_4_2211 : chk (P8F c7_4 T7_4) 6 3 2 [2, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32211)
  interval_cases c
  · exact n7_4_02211
  · exact n7_4_12211
  · exact n7_4_22211
theorem n7_4_3211 : chk (P8F c7_4 T7_4) 6 3 3 [3, 2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_43211)
  interval_cases c
  · exact n7_4_03211
  · exact n7_4_13211
  · exact n7_4_23211
  · exact n7_4_33211
theorem n7_4_211 : chk (P8F c7_4 T7_4) 6 4 2 [2, 1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_3211)
  interval_cases c
  · exact n7_4_0211
  · exact n7_4_1211
  · exact n7_4_2211
theorem n7_4_11 : chk (P8F c7_4 T7_4) 6 5 1 [1, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_211)
  interval_cases c
  · exact n7_4_011
  · exact n7_4_111
theorem n7_4_0021 : chk (P8F c7_4 T7_4) 6 3 2 [0, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_30021)
  interval_cases c
  · exact n7_4_00021
  · exact n7_4_10021
  · exact n7_4_20021
theorem n7_4_1021 : chk (P8F c7_4 T7_4) 6 3 2 [1, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_31021)
  interval_cases c
  · exact n7_4_01021
  · exact n7_4_11021
  · exact n7_4_21021
theorem n7_4_2021 : chk (P8F c7_4 T7_4) 6 3 2 [2, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32021)
  interval_cases c
  · exact n7_4_02021
  · exact n7_4_12021
  · exact n7_4_22021
theorem n7_4_3021 : chk (P8F c7_4 T7_4) 6 3 3 [3, 0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_43021)
  interval_cases c
  · exact n7_4_03021
  · exact n7_4_13021
  · exact n7_4_23021
  · exact n7_4_33021
theorem n7_4_021 : chk (P8F c7_4 T7_4) 6 4 2 [0, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_3021)
  interval_cases c
  · exact n7_4_0021
  · exact n7_4_1021
  · exact n7_4_2021
theorem n7_4_0121 : chk (P8F c7_4 T7_4) 6 3 2 [0, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_30121)
  interval_cases c
  · exact n7_4_00121
  · exact n7_4_10121
  · exact n7_4_20121
theorem n7_4_1121 : chk (P8F c7_4 T7_4) 6 3 2 [1, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_31121)
  interval_cases c
  · exact n7_4_01121
  · exact n7_4_11121
  · exact n7_4_21121
theorem n7_4_2121 : chk (P8F c7_4 T7_4) 6 3 2 [2, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32121)
  interval_cases c
  · exact n7_4_02121
  · exact n7_4_12121
  · exact n7_4_22121
theorem n7_4_3121 : chk (P8F c7_4 T7_4) 6 3 3 [3, 1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_43121)
  interval_cases c
  · exact n7_4_03121
  · exact n7_4_13121
  · exact n7_4_23121
  · exact n7_4_33121
theorem n7_4_121 : chk (P8F c7_4 T7_4) 6 4 2 [1, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_3121)
  interval_cases c
  · exact n7_4_0121
  · exact n7_4_1121
  · exact n7_4_2121
theorem n7_4_0221 : chk (P8F c7_4 T7_4) 6 3 2 [0, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_30221)
  interval_cases c
  · exact n7_4_00221
  · exact n7_4_10221
  · exact n7_4_20221
theorem n7_4_1221 : chk (P8F c7_4 T7_4) 6 3 2 [1, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_31221)
  interval_cases c
  · exact n7_4_01221
  · exact n7_4_11221
  · exact n7_4_21221
theorem n7_4_2221 : chk (P8F c7_4 T7_4) 6 3 2 [2, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_32221)
  interval_cases c
  · exact n7_4_02221
  · exact n7_4_12221
  · exact n7_4_22221
theorem n7_4_3221 : chk (P8F c7_4 T7_4) 6 3 3 [3, 2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_43221)
  interval_cases c
  · exact n7_4_03221
  · exact n7_4_13221
  · exact n7_4_23221
  · exact n7_4_33221
theorem n7_4_221 : chk (P8F c7_4 T7_4) 6 4 2 [2, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_3221)
  interval_cases c
  · exact n7_4_0221
  · exact n7_4_1221
  · exact n7_4_2221
theorem n7_4_0321 : chk (P8F c7_4 T7_4) 6 3 3 [0, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_40321)
  interval_cases c
  · exact n7_4_00321
  · exact n7_4_10321
  · exact n7_4_20321
  · exact n7_4_30321
theorem n7_4_1321 : chk (P8F c7_4 T7_4) 6 3 3 [1, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_41321)
  interval_cases c
  · exact n7_4_01321
  · exact n7_4_11321
  · exact n7_4_21321
  · exact n7_4_31321
theorem n7_4_2321 : chk (P8F c7_4 T7_4) 6 3 3 [2, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_42321)
  interval_cases c
  · exact n7_4_02321
  · exact n7_4_12321
  · exact n7_4_22321
  · exact n7_4_32321
theorem n7_4_3321 : chk (P8F c7_4 T7_4) 6 3 3 [3, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_43321)
  interval_cases c
  · exact n7_4_03321
  · exact n7_4_13321
  · exact n7_4_23321
  · exact n7_4_33321
theorem n7_4_4321 : chk (P8F c7_4 T7_4) 6 3 4 [4, 3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_54321)
  interval_cases c
  · exact n7_4_04321
  · exact n7_4_14321
  · exact n7_4_24321
  · exact n7_4_34321
  · exact n7_4_44321
theorem n7_4_321 : chk (P8F c7_4 T7_4) 6 4 3 [3, 2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_4321)
  interval_cases c
  · exact n7_4_0321
  · exact n7_4_1321
  · exact n7_4_2321
  · exact n7_4_3321
theorem n7_4_21 : chk (P8F c7_4 T7_4) 6 5 2 [2, 1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_321)
  interval_cases c
  · exact n7_4_021
  · exact n7_4_121
  · exact n7_4_221
theorem n7_4_1 : chk (P8F c7_4 T7_4) 6 6 1 [1] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_21)
  interval_cases c
  · exact n7_4_01
  · exact n7_4_11
theorem n7_4_top : chk (P8F c7_4 T7_4) 6 7 0 [] = true := by
  refine chk_step (fun c hc => ?_) (fun h => n7_4_1)
  interval_cases c
  · exact n7_4_0

theorem win7_4 {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure (6 + 1) p) (hθ : IsDensity p θ) {β : ℝ} (hβ : 0 < β) (hw : Real.exp β - 1 = (2249 / 2000)) :
    ¬ ((67 / 100) ≤ θ β ∧ θ β ≤ (8763 / 10000)) := by
  refine window (m := 6) (a := (5131 / 50000)) (l := (0 / 1)) (by norm_num) c7_4 (ms8 T7_4) (ms8_sym T7_4) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ (by decide) (chk_fast n7_4_top) ?_ ?_ hp hθ hβ hw
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := (2124501 - 1 / 1000) / 1000000 / (1 + (2249 / 2000))) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)).trans (by norm_num [c7_4])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_4])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := (2124501 - 1 / 1000) / 1000000 / (1 + (2249 / 2000))) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)).trans (by norm_num [c7_4])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_4])
  · exact exp_ub (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial, c7_4])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := 933555933 / 1000000000) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by positivity)).trans_lt (by norm_num [c7_4])
  · refine (mul_le_mul_of_nonneg_left (exp_ub (y := 913999819 / 1000000000) (by norm_num [abs_le]) (by norm_num [sum_range_succ, Nat.factorial])) (by positivity)).trans_lt (by norm_num [c7_4])

end Potts
