/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4T4

/-! q = 7, window 4: pieces of the check (generated file). -/

set_option Elab.async false

namespace Potts

theorem n7_4_000 : chk (P8F c7_4 T7_4) 6 4 0 [0, 0, 0] = true := by decide +kernel
theorem n7_4_0100 : chk (P8F c7_4 T7_4) 6 3 1 [0, 1, 0, 0] = true := by decide +kernel
theorem n7_4_1100 : chk (P8F c7_4 T7_4) 6 3 1 [1, 1, 0, 0] = true := by decide +kernel
theorem n7_4_02100 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 1, 0, 0] = true := by decide +kernel
theorem n7_4_12100 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 1, 0, 0] = true := by decide +kernel
theorem n7_4_22100 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 1, 0, 0] = true := by decide +kernel
theorem n7_4_32100 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 1, 0, 0] = true := by decide +kernel
theorem n7_4_0010 : chk (P8F c7_4 T7_4) 6 3 1 [0, 0, 1, 0] = true := by decide +kernel
theorem n7_4_1010 : chk (P8F c7_4 T7_4) 6 3 1 [1, 0, 1, 0] = true := by decide +kernel
theorem n7_4_02010 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 0, 1, 0] = true := by decide +kernel
theorem n7_4_12010 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 0, 1, 0] = true := by decide +kernel
theorem n7_4_22010 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 0, 1, 0] = true := by decide +kernel
theorem n7_4_32010 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 0, 1, 0] = true := by decide +kernel
theorem n7_4_0110 : chk (P8F c7_4 T7_4) 6 3 1 [0, 1, 1, 0] = true := by decide +kernel
theorem n7_4_1110 : chk (P8F c7_4 T7_4) 6 3 1 [1, 1, 1, 0] = true := by decide +kernel
theorem n7_4_02110 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 1, 1, 0] = true := by decide +kernel
theorem n7_4_12110 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 1, 1, 0] = true := by decide +kernel
theorem n7_4_22110 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 1, 1, 0] = true := by decide +kernel
theorem n7_4_32110 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 1, 1, 0] = true := by decide +kernel
theorem n7_4_00210 : chk (P8F c7_4 T7_4) 6 2 2 [0, 0, 2, 1, 0] = true := by decide +kernel
theorem n7_4_10210 : chk (P8F c7_4 T7_4) 6 2 2 [1, 0, 2, 1, 0] = true := by decide +kernel
theorem n7_4_20210 : chk (P8F c7_4 T7_4) 6 2 2 [2, 0, 2, 1, 0] = true := by decide +kernel
theorem n7_4_30210 : chk (P8F c7_4 T7_4) 6 2 3 [3, 0, 2, 1, 0] = true := by decide +kernel
theorem n7_4_01210 : chk (P8F c7_4 T7_4) 6 2 2 [0, 1, 2, 1, 0] = true := by decide +kernel
theorem n7_4_11210 : chk (P8F c7_4 T7_4) 6 2 2 [1, 1, 2, 1, 0] = true := by decide +kernel
theorem n7_4_21210 : chk (P8F c7_4 T7_4) 6 2 2 [2, 1, 2, 1, 0] = true := by decide +kernel
theorem n7_4_31210 : chk (P8F c7_4 T7_4) 6 2 3 [3, 1, 2, 1, 0] = true := by decide +kernel
theorem n7_4_02210 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 2, 1, 0] = true := by decide +kernel
theorem n7_4_12210 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 2, 1, 0] = true := by decide +kernel
theorem n7_4_22210 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 2, 1, 0] = true := by decide +kernel
theorem n7_4_32210 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 2, 1, 0] = true := by decide +kernel
theorem n7_4_03210 : chk (P8F c7_4 T7_4) 6 2 3 [0, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_4_13210 : chk (P8F c7_4 T7_4) 6 2 3 [1, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_4_23210 : chk (P8F c7_4 T7_4) 6 2 3 [2, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_4_33210 : chk (P8F c7_4 T7_4) 6 2 3 [3, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_4_43210 : chk (P8F c7_4 T7_4) 6 2 4 [4, 3, 2, 1, 0] = true := by decide +kernel
theorem n7_4_0001 : chk (P8F c7_4 T7_4) 6 3 1 [0, 0, 0, 1] = true := by decide +kernel
theorem n7_4_1001 : chk (P8F c7_4 T7_4) 6 3 1 [1, 0, 0, 1] = true := by decide +kernel
theorem n7_4_02001 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 0, 0, 1] = true := by decide +kernel
theorem n7_4_12001 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 0, 0, 1] = true := by decide +kernel
theorem n7_4_22001 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 0, 0, 1] = true := by decide +kernel
theorem n7_4_32001 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 0, 0, 1] = true := by decide +kernel
theorem n7_4_0101 : chk (P8F c7_4 T7_4) 6 3 1 [0, 1, 0, 1] = true := by decide +kernel
theorem n7_4_1101 : chk (P8F c7_4 T7_4) 6 3 1 [1, 1, 0, 1] = true := by decide +kernel
theorem n7_4_02101 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 1, 0, 1] = true := by decide +kernel
theorem n7_4_12101 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 1, 0, 1] = true := by decide +kernel
theorem n7_4_22101 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 1, 0, 1] = true := by decide +kernel
theorem n7_4_32101 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 1, 0, 1] = true := by decide +kernel
theorem n7_4_00201 : chk (P8F c7_4 T7_4) 6 2 2 [0, 0, 2, 0, 1] = true := by decide +kernel
theorem n7_4_10201 : chk (P8F c7_4 T7_4) 6 2 2 [1, 0, 2, 0, 1] = true := by decide +kernel
theorem n7_4_20201 : chk (P8F c7_4 T7_4) 6 2 2 [2, 0, 2, 0, 1] = true := by decide +kernel
theorem n7_4_30201 : chk (P8F c7_4 T7_4) 6 2 3 [3, 0, 2, 0, 1] = true := by decide +kernel
theorem n7_4_01201 : chk (P8F c7_4 T7_4) 6 2 2 [0, 1, 2, 0, 1] = true := by decide +kernel
theorem n7_4_11201 : chk (P8F c7_4 T7_4) 6 2 2 [1, 1, 2, 0, 1] = true := by decide +kernel
theorem n7_4_21201 : chk (P8F c7_4 T7_4) 6 2 2 [2, 1, 2, 0, 1] = true := by decide +kernel
theorem n7_4_31201 : chk (P8F c7_4 T7_4) 6 2 3 [3, 1, 2, 0, 1] = true := by decide +kernel
theorem n7_4_02201 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 2, 0, 1] = true := by decide +kernel
theorem n7_4_12201 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 2, 0, 1] = true := by decide +kernel
theorem n7_4_22201 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 2, 0, 1] = true := by decide +kernel
theorem n7_4_32201 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 2, 0, 1] = true := by decide +kernel
theorem n7_4_03201 : chk (P8F c7_4 T7_4) 6 2 3 [0, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_4_13201 : chk (P8F c7_4 T7_4) 6 2 3 [1, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_4_23201 : chk (P8F c7_4 T7_4) 6 2 3 [2, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_4_33201 : chk (P8F c7_4 T7_4) 6 2 3 [3, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_4_43201 : chk (P8F c7_4 T7_4) 6 2 4 [4, 3, 2, 0, 1] = true := by decide +kernel
theorem n7_4_0011 : chk (P8F c7_4 T7_4) 6 3 1 [0, 0, 1, 1] = true := by decide +kernel
theorem n7_4_1011 : chk (P8F c7_4 T7_4) 6 3 1 [1, 0, 1, 1] = true := by decide +kernel
theorem n7_4_02011 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 0, 1, 1] = true := by decide +kernel
theorem n7_4_12011 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 0, 1, 1] = true := by decide +kernel
theorem n7_4_22011 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 0, 1, 1] = true := by decide +kernel
theorem n7_4_32011 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 0, 1, 1] = true := by decide +kernel
theorem n7_4_0111 : chk (P8F c7_4 T7_4) 6 3 1 [0, 1, 1, 1] = true := by decide +kernel
theorem n7_4_1111 : chk (P8F c7_4 T7_4) 6 3 1 [1, 1, 1, 1] = true := by decide +kernel
theorem n7_4_02111 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 1, 1, 1] = true := by decide +kernel
theorem n7_4_12111 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 1, 1, 1] = true := by decide +kernel
theorem n7_4_22111 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 1, 1, 1] = true := by decide +kernel
theorem n7_4_32111 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 1, 1, 1] = true := by decide +kernel
theorem n7_4_00211 : chk (P8F c7_4 T7_4) 6 2 2 [0, 0, 2, 1, 1] = true := by decide +kernel
theorem n7_4_10211 : chk (P8F c7_4 T7_4) 6 2 2 [1, 0, 2, 1, 1] = true := by decide +kernel
theorem n7_4_20211 : chk (P8F c7_4 T7_4) 6 2 2 [2, 0, 2, 1, 1] = true := by decide +kernel
theorem n7_4_30211 : chk (P8F c7_4 T7_4) 6 2 3 [3, 0, 2, 1, 1] = true := by decide +kernel
theorem n7_4_01211 : chk (P8F c7_4 T7_4) 6 2 2 [0, 1, 2, 1, 1] = true := by decide +kernel
theorem n7_4_11211 : chk (P8F c7_4 T7_4) 6 2 2 [1, 1, 2, 1, 1] = true := by decide +kernel
theorem n7_4_21211 : chk (P8F c7_4 T7_4) 6 2 2 [2, 1, 2, 1, 1] = true := by decide +kernel
theorem n7_4_31211 : chk (P8F c7_4 T7_4) 6 2 3 [3, 1, 2, 1, 1] = true := by decide +kernel
theorem n7_4_02211 : chk (P8F c7_4 T7_4) 6 2 2 [0, 2, 2, 1, 1] = true := by decide +kernel
theorem n7_4_12211 : chk (P8F c7_4 T7_4) 6 2 2 [1, 2, 2, 1, 1] = true := by decide +kernel
theorem n7_4_22211 : chk (P8F c7_4 T7_4) 6 2 2 [2, 2, 2, 1, 1] = true := by decide +kernel
theorem n7_4_32211 : chk (P8F c7_4 T7_4) 6 2 3 [3, 2, 2, 1, 1] = true := by decide +kernel

end Potts
