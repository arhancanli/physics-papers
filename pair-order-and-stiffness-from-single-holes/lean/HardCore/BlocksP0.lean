import HardCore.Blocks0

namespace BoseHubbard
open Finset


theorem piece_low0 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(0, 0), (42, 171)] ≤ 380650337644 := by
  decide +kernel
theorem piece_low1 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(171, 681), (384, 1522)] ≤ 338294965175 := by
  decide +kernel
theorem piece_low2 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(681, 2678), (1061, 4130)] ≤ 294022072347 := by
  decide +kernel
theorem piece_low3 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(1522, 5853), (2061, 7816)] ≤ 252221203236 := by
  decide +kernel
theorem piece_low4 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(2678, 9986), (3368, 12325)] ≤ 213153665138 := by
  decide +kernel
theorem piece_low5 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(4130, 14793), (4959, 17348)] ≤ 177503124298 := by
  decide +kernel

end BoseHubbard
