import HardCore.Blocks0

namespace BoseHubbard
open Finset


theorem piece_high6 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(5853, 19946), (6806, 22542)] ≤ 367291088070 := by
  decide +kernel
theorem piece_high7 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(7816, 25092), (8877, 27554)] ≤ 308161294470 := by
  decide +kernel
theorem piece_high8 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(9986, 29886), (11137, 32048)] ≤ 256510415560 := by
  decide +kernel
theorem piece_high9 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(12325, 34006), (13546, 35728)] ≤ 212273182441 := by
  decide +kernel
theorem piece_high10 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(14793, 37185), (16063, 38355)] ≤ 175211135250 := by
  decide +kernel
theorem piece_high11 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(17348, 39220), (18644, 39769)] ≤ 144380550868 := by
  decide +kernel

end BoseHubbard
