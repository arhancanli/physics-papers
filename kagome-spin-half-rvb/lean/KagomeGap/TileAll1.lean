import KagomeGap.TileData

/-! The list of TileData contains every label with an even number of legs used inside. -/

namespace KagomeGap.Kagome.Tile
set_option maxRecDepth 100000
theorem cplt0 : good2 none none = true := by decide +kernel
theorem cplt1 : good2 none (some 0) = true := by decide +kernel
theorem cplt2 : good2 none (some 1) = true := by decide +kernel
theorem cplt3 : good2 (some 0) none = true := by decide +kernel
theorem cplt4 : good2 (some 0) (some 0) = true := by decide +kernel
end KagomeGap.Kagome.Tile
