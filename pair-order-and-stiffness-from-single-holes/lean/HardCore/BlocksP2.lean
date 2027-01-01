import HardCore.Blocks0

namespace BoseHubbard
open Finset


theorem piece_low12 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(19946, 39769), (21247, 39220)] ≤ 31263931449 := by
  decide +kernel
theorem piece_low13 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(22542, 38355), (23825, 37185)] ≤ 22499935780 := by
  decide +kernel
theorem piece_low14 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(25092, 35728), (26337, 34006)] ≤ 15674111851 := by
  decide +kernel
theorem piece_low15 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(27554, 32048), (28739, 29886)] ≤ 10505684698 := by
  decide +kernel
theorem piece_low16 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(29886, 27554), (30990, 25092)] ≤ 6719164342 := by
  decide +kernel
theorem piece_low17 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(32048, 22542), (33055, 19946)] ≤ 4054015534 := by
  decide +kernel

end BoseHubbard
