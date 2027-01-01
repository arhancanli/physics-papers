import KagomeGap.TileData

/-! The table of TileData is triangular, next rows. -/

namespace KagomeGap.Kagome.Tile
set_option maxRecDepth 100000
theorem chk4 : chkN 25 (labs.drop 85) (funs.drop 85) = true := by decide +kernel
theorem chk5 : chkN 30 (labs.drop 110) (funs.drop 110) = true := by decide +kernel
theorem chk6 : chkN 40 (labs.drop 140) (funs.drop 140) = true := by decide +kernel
end KagomeGap.Kagome.Tile
