import HardCore.Blocks0

namespace BoseHubbard
open Finset


theorem piece_low18 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(34006, 17348), (34898, 14793)] ≤ 2270085380 := by
  decide +kernel
theorem piece_low19 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(35728, 12325), (36491, 9986)] ≤ 1150415390 := by
  decide +kernel
theorem piece_low20 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(37185, 7816), (37807, 5853)] ≤ 507744011 := by
  decide +kernel
theorem piece_low21 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(38355, 4130), (38826, 2678)] ≤ 182534061 := by
  decide +kernel
theorem piece_low22 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(39220, 1522), (39535, 681)] ≤ 47076024 := by
  decide +kernel
theorem piece_low23 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(39769, 171), (39922, 0)] ≤ 6480999 := by
  decide +kernel

end BoseHubbard
