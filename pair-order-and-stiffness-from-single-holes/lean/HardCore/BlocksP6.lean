import HardCore.Blocks0

namespace BoseHubbard
open Finset


theorem piece_high12 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(19946, 39769), (21247, 39220)] ≤ 119161097794 := by
  decide +kernel
theorem piece_high13 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(22542, 38355), (23825, 37185)] ≤ 98654913416 := by
  decide +kernel
theorem piece_high14 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(25092, 35728), (26337, 34006)] ≤ 81799808769 := by
  decide +kernel
theorem piece_high15 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(27554, 32048), (28739, 29886)] ≤ 68134998672 := by
  decide +kernel
theorem piece_high16 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(29886, 27554), (30990, 25092)] ≤ 57258566648 := by
  decide +kernel
theorem piece_high17 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(32048, 22542), (33055, 19946)] ≤ 48818882624 := by
  decide +kernel

end BoseHubbard
