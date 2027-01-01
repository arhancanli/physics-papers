import HardCore.Blocks0

namespace BoseHubbard
open Finset


theorem piece_high0 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(0, 0), (42, 171)] ≤ 847475160214 := by
  decide +kernel
theorem piece_high1 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(171, 681), (384, 1522)] ≤ 761091353992 := by
  decide +kernel
theorem piece_high2 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(681, 2678), (1061, 4130)] ≤ 671877188927 := by
  decide +kernel
theorem piece_high3 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(1522, 5853), (2061, 7816)] ≤ 587228230050 := by
  decide +kernel
theorem piece_high4 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(2678, 9986), (3368, 12325)] ≤ 507450275022 := by
  decide +kernel
theorem piece_high5 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(4130, 14793), (4959, 17348)] ≤ 433853118928 := by
  decide +kernel

end BoseHubbard
