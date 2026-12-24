/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.DataVectors

/-! Data and checks for the coupling and the anisotropy: vectors with 44 bits for every state of a sector. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace RB
theorem w1ok : wOK R14 W1 cs14 = true := by decide +kernel
theorem w2ok : wOK R21 W2 cs21 = true := by decide +kernel
theorem q2sup : (List.range 1024).all (fun i => decide (ky i = 20) || decide (ozZ false (vk R21 W2) i = 0)) = true := by decide +kernel
theorem q1sup : (List.range 1024).all (fun i => decide (ky i = 13) || decide (ozZ false (vk R14 W1) i = 0)) = true := by decide +kernel
theorem kBp0 : bOK R20 cs20 Bp0 = true := by decide +kernel
theorem kBp1 : bOK R20 cs20 Bp1 = true := by decide +kernel
theorem kBp2 : bOK R20 cs20 Bp2 = true := by decide +kernel
theorem kBp3 : bOK R20 cs20 Bp3 = true := by decide +kernel
theorem kBp4 : bOK R20 cs20 Bp4 = true := by decide +kernel
theorem kBp5 : bOK R20 cs20 Bp5 = true := by decide +kernel
theorem kBp6 : bOK R20 cs20 Bp6 = true := by decide +kernel
theorem kBp7 : bOK R20 cs20 Bp7 = true := by decide +kernel
theorem kBp8 : bOK R20 cs20 Bp8 = true := by decide +kernel
theorem kBp9 : bOK R20 cs20 Bp9 = true := by decide +kernel
theorem kBp10 : bOK R20 cs20 Bp10 = true := by decide +kernel
theorem kBp : bOK R20 cs20 Bp = true := bOK_append kBp0 (bOK_append kBp1 (bOK_append kBp2 (bOK_append kBp3 (bOK_append kBp4 (bOK_append kBp5 (bOK_append kBp6 (bOK_append kBp7 (bOK_append kBp8 (bOK_append kBp9 (kBp10))))))))))
theorem kBm0 : bOK R13 cs13 Bm0 = true := by decide +kernel
theorem kBm1 : bOK R13 cs13 Bm1 = true := by decide +kernel
theorem kBm2 : bOK R13 cs13 Bm2 = true := by decide +kernel
theorem kBm3 : bOK R13 cs13 Bm3 = true := by decide +kernel
theorem kBm : bOK R13 cs13 Bm = true := bOK_append kBm0 (bOK_append kBm1 (bOK_append kBm2 (kBm3)))
theorem dBp : dOK R20 cs20 (ozZ false (vk R21 W2)) Bp = true := by decide +kernel
theorem dBm : dOK R13 cs13 (ozZ false (vk R14 W1)) Bm = true := by decide +kernel
theorem cr : Bp.map (fun q => (cs14.map fun i => vk R14 W1 i * ozZ true (vk R20 q.1) i).sum) = Cr := by decide +kernel
theorem cp : Bp.map (fun q => (cs20.map fun i => ozZ false (vk R21 W2) i * vk R20 q.1 i).sum) = Cp := by decide +kernel
theorem cm : Bm.map (fun q => (cs13.map fun i => ozZ false (vk R14 W1) i * vk R13 q.1 i).sum) = Cm := by decide +kernel
theorem qr : 2 ^ 114 * 668 ≤ 100 * flS (Cr.zip (Bp.map (·.2))) := by decide +kernel
theorem qx : 1000 * (flS (Cp.zip (Bp.map (·.2)) ++ (Cm.map (-·)).zip (Bm.map (·.2))) + 20000) ≤ 2 ^ 114 * 4 * 94 := by decide +kernel
end RB
