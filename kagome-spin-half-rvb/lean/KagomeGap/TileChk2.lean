import KagomeGap.TileData

/-! The table of TileData is triangular, next rows. -/

namespace KagomeGap.Kagome.Tile
set_option maxRecDepth 100000
theorem chk7 : chkN 60 (labs.drop 180) (funs.drop 180) = true := by decide +kernel
#print axioms chk7
end KagomeGap.Kagome.Tile
