import HardCore.Blocks0

namespace BoseHubbard
open Finset


theorem piece_high18 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(34006, 17348), (34898, 14793)] ≤ 42540562382 := by
  decide +kernel
theorem piece_high19 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(35728, 12325), (36491, 9986)] ≤ 38232784007 := by
  decide +kernel
theorem piece_high20 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(37185, 7816), (37807, 5853)] ≤ 35830614659 := by
  decide +kernel
theorem piece_high21 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(38355, 4130), (38826, 2678)] ≤ 35442429714 := by
  decide +kernel
theorem piece_high22 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(39220, 1522), (39535, 681)] ≤ 37546085025 := by
  decide +kernel
theorem piece_high23 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(39769, 171), (39922, 0)] ≤ 41615594895 := by
  decide +kernel

end BoseHubbard
