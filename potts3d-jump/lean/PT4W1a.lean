/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4T1

/-! q = 7, window 1: pieces of the check (generated file). -/

set_option Elab.async false

namespace Potts

theorem n7_1_000 : chk (P8F c7_1 T7_1) 6 4 0 [0, 0, 0] = true := by decide +kernel
theorem n7_1_0100 : chk (P8F c7_1 T7_1) 6 3 1 [0, 1, 0, 0] = true := by decide +kernel
theorem n7_1_1100 : chk (P8F c7_1 T7_1) 6 3 1 [1, 1, 0, 0] = true := by decide +kernel
theorem n7_1_02100 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 1, 0, 0] = true := by decide +kernel
theorem n7_1_12100 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 1, 0, 0] = true := by decide +kernel
theorem n7_1_22100 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 1, 0, 0] = true := by decide +kernel
theorem n7_1_32100 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 1, 0, 0] = true := by decide +kernel
theorem n7_1_0010 : chk (P8F c7_1 T7_1) 6 3 1 [0, 0, 1, 0] = true := by decide +kernel
theorem n7_1_1010 : chk (P8F c7_1 T7_1) 6 3 1 [1, 0, 1, 0] = true := by decide +kernel
theorem n7_1_02010 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 0, 1, 0] = true := by decide +kernel
theorem n7_1_12010 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 0, 1, 0] = true := by decide +kernel
theorem n7_1_22010 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 0, 1, 0] = true := by decide +kernel
theorem n7_1_32010 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 0, 1, 0] = true := by decide +kernel
theorem n7_1_0110 : chk (P8F c7_1 T7_1) 6 3 1 [0, 1, 1, 0] = true := by decide +kernel
theorem n7_1_1110 : chk (P8F c7_1 T7_1) 6 3 1 [1, 1, 1, 0] = true := by decide +kernel
theorem n7_1_02110 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 1, 1, 0] = true := by decide +kernel
theorem n7_1_12110 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 1, 1, 0] = true := by decide +kernel
theorem n7_1_22110 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 1, 1, 0] = true := by decide +kernel
theorem n7_1_32110 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 1, 1, 0] = true := by decide +kernel
theorem n7_1_00210 : chk (P8F c7_1 T7_1) 6 2 2 [0, 0, 2, 1, 0] = true := by decide +kernel
theorem n7_1_10210 : chk (P8F c7_1 T7_1) 6 2 2 [1, 0, 2, 1, 0] = true := by decide +kernel
theorem n7_1_20210 : chk (P8F c7_1 T7_1) 6 2 2 [2, 0, 2, 1, 0] = true := by decide +kernel
theorem n7_1_30210 : chk (P8F c7_1 T7_1) 6 2 3 [3, 0, 2, 1, 0] = true := by decide +kernel
theorem n7_1_01210 : chk (P8F c7_1 T7_1) 6 2 2 [0, 1, 2, 1, 0] = true := by decide +kernel
theorem n7_1_11210 : chk (P8F c7_1 T7_1) 6 2 2 [1, 1, 2, 1, 0] = true := by decide +kernel
theorem n7_1_21210 : chk (P8F c7_1 T7_1) 6 2 2 [2, 1, 2, 1, 0] = true := by decide +kernel
theorem n7_1_31210 : chk (P8F c7_1 T7_1) 6 2 3 [3, 1, 2, 1, 0] = true := by decide +kernel
theorem n7_1_02210 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 2, 1, 0] = true := by decide +kernel
theorem n7_1_12210 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 2, 1, 0] = true := by decide +kernel
theorem n7_1_22210 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 2, 1, 0] = true := by decide +kernel
theorem n7_1_32210 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 2, 1, 0] = true := by decide +kernel
theorem n7_1_03210 : chk (P8F c7_1 T7_1) 6 2 3 [0, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_1_13210 : chk (P8F c7_1 T7_1) 6 2 3 [1, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_1_23210 : chk (P8F c7_1 T7_1) 6 2 3 [2, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_1_33210 : chk (P8F c7_1 T7_1) 6 2 3 [3, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_1_43210 : chk (P8F c7_1 T7_1) 6 2 4 [4, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_1_0001 : chk (P8F c7_1 T7_1) 6 3 1 [0, 0, 0, 1] = true := by decide +kernel
theorem n7_1_1001 : chk (P8F c7_1 T7_1) 6 3 1 [1, 0, 0, 1] = true := by decide +kernel
theorem n7_1_02001 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 0, 0, 1] = true := by decide +kernel
theorem n7_1_12001 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 0, 0, 1] = true := by decide +kernel
theorem n7_1_22001 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 0, 0, 1] = true := by decide +kernel
theorem n7_1_32001 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 0, 0, 1] = true := by decide +kernel
theorem n7_1_0101 : chk (P8F c7_1 T7_1) 6 3 1 [0, 1, 0, 1] = true := by decide +kernel
theorem n7_1_1101 : chk (P8F c7_1 T7_1) 6 3 1 [1, 1, 0, 1] = true := by decide +kernel
theorem n7_1_02101 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 1, 0, 1] = true := by decide +kernel
theorem n7_1_12101 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 1, 0, 1] = true := by decide +kernel
theorem n7_1_22101 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 1, 0, 1] = true := by decide +kernel
theorem n7_1_32101 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 1, 0, 1] = true := by decide +kernel
theorem n7_1_00201 : chk (P8F c7_1 T7_1) 6 2 2 [0, 0, 2, 0, 1] = true := by decide +kernel
theorem n7_1_10201 : chk (P8F c7_1 T7_1) 6 2 2 [1, 0, 2, 0, 1] = true := by decide +kernel
theorem n7_1_20201 : chk (P8F c7_1 T7_1) 6 2 2 [2, 0, 2, 0, 1] = true := by decide +kernel
theorem n7_1_30201 : chk (P8F c7_1 T7_1) 6 2 3 [3, 0, 2, 0, 1] = true := by decide +kernel
theorem n7_1_01201 : chk (P8F c7_1 T7_1) 6 2 2 [0, 1, 2, 0, 1] = true := by decide +kernel
theorem n7_1_11201 : chk (P8F c7_1 T7_1) 6 2 2 [1, 1, 2, 0, 1] = true := by decide +kernel
theorem n7_1_21201 : chk (P8F c7_1 T7_1) 6 2 2 [2, 1, 2, 0, 1] = true := by decide +kernel
theorem n7_1_31201 : chk (P8F c7_1 T7_1) 6 2 3 [3, 1, 2, 0, 1] = true := by decide +kernel
theorem n7_1_02201 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 2, 0, 1] = true := by decide +kernel
theorem n7_1_12201 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 2, 0, 1] = true := by decide +kernel
theorem n7_1_22201 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 2, 0, 1] = true := by decide +kernel
theorem n7_1_32201 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 2, 0, 1] = true := by decide +kernel
theorem n7_1_03201 : chk (P8F c7_1 T7_1) 6 2 3 [0, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_1_13201 : chk (P8F c7_1 T7_1) 6 2 3 [1, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_1_23201 : chk (P8F c7_1 T7_1) 6 2 3 [2, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_1_33201 : chk (P8F c7_1 T7_1) 6 2 3 [3, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_1_43201 : chk (P8F c7_1 T7_1) 6 2 4 [4, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_1_0011 : chk (P8F c7_1 T7_1) 6 3 1 [0, 0, 1, 1] = true := by decide +kernel
theorem n7_1_1011 : chk (P8F c7_1 T7_1) 6 3 1 [1, 0, 1, 1] = true := by decide +kernel
theorem n7_1_02011 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 0, 1, 1] = true := by decide +kernel
theorem n7_1_12011 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 0, 1, 1] = true := by decide +kernel
theorem n7_1_22011 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 0, 1, 1] = true := by decide +kernel
theorem n7_1_32011 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 0, 1, 1] = true := by decide +kernel
theorem n7_1_0111 : chk (P8F c7_1 T7_1) 6 3 1 [0, 1, 1, 1] = true := by decide +kernel
theorem n7_1_1111 : chk (P8F c7_1 T7_1) 6 3 1 [1, 1, 1, 1] = true := by decide +kernel
theorem n7_1_02111 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 1, 1, 1] = true := by decide +kernel
theorem n7_1_12111 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 1, 1, 1] = true := by decide +kernel
theorem n7_1_22111 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 1, 1, 1] = true := by decide +kernel
theorem n7_1_32111 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 1, 1, 1] = true := by decide +kernel
theorem n7_1_00211 : chk (P8F c7_1 T7_1) 6 2 2 [0, 0, 2, 1, 1] = true := by decide +kernel
theorem n7_1_10211 : chk (P8F c7_1 T7_1) 6 2 2 [1, 0, 2, 1, 1] = true := by decide +kernel
theorem n7_1_20211 : chk (P8F c7_1 T7_1) 6 2 2 [2, 0, 2, 1, 1] = true := by decide +kernel
theorem n7_1_30211 : chk (P8F c7_1 T7_1) 6 2 3 [3, 0, 2, 1, 1] = true := by decide +kernel
theorem n7_1_01211 : chk (P8F c7_1 T7_1) 6 2 2 [0, 1, 2, 1, 1] = true := by decide +kernel
theorem n7_1_11211 : chk (P8F c7_1 T7_1) 6 2 2 [1, 1, 2, 1, 1] = true := by decide +kernel
theorem n7_1_21211 : chk (P8F c7_1 T7_1) 6 2 2 [2, 1, 2, 1, 1] = true := by decide +kernel
theorem n7_1_31211 : chk (P8F c7_1 T7_1) 6 2 3 [3, 1, 2, 1, 1] = true := by decide +kernel
theorem n7_1_02211 : chk (P8F c7_1 T7_1) 6 2 2 [0, 2, 2, 1, 1] = true := by decide +kernel
theorem n7_1_12211 : chk (P8F c7_1 T7_1) 6 2 2 [1, 2, 2, 1, 1] = true := by decide +kernel
theorem n7_1_22211 : chk (P8F c7_1 T7_1) 6 2 2 [2, 2, 2, 1, 1] = true := by decide +kernel
theorem n7_1_32211 : chk (P8F c7_1 T7_1) 6 2 3 [3, 2, 2, 1, 1] = true := by decide +kernel

end Potts
