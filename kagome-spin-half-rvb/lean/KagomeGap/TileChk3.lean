import KagomeGap.TileData

/-! The table of TileData is triangular, next rows. -/

namespace KagomeGap.Kagome.Tile
set_option maxRecDepth 100000
theorem chk8 : chkN 60 (labs.drop 240) (funs.drop 240) = true := by decide +kernel
theorem chk9 : chkN 65 (labs.drop 300) (funs.drop 300) = true := by decide +kernel
#print axioms chk9
end KagomeGap.Kagome.Tile
