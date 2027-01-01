import HardCore.Blocks0

namespace BoseHubbard
open Finset


theorem piece_low6 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(5853, 19946), (6806, 22542)] ≤ 145680009167 := by
  decide +kernel
theorem piece_low7 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(7816, 25092), (8877, 27554)] ≤ 117810733608 := by
  decide +kernel
theorem piece_low8 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(9986, 29886), (11137, 32048)] ≤ 93796587253 := by
  decide +kernel
theorem piece_low9 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(12325, 34006), (13546, 35728)] ≤ 73427925306 := by
  decide +kernel
theorem piece_low10 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(14793, 37185), (16063, 38355)] ≤ 56412528887 := by
  decide +kernel
theorem piece_low11 : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) [(17348, 39220), (18644, 39769)] ≤ 42429903474 := by
  decide +kernel

end BoseHubbard
