import KagomeGap.TileData

/-! The list of TileData contains every label with an even number of legs used inside. -/

namespace KagomeGap.Kagome.Tile
set_option maxRecDepth 100000
theorem cplt5 : good2 (some 0) (some 1) = true := by decide +kernel
theorem cplt6 : good2 (some 1) none = true := by decide +kernel
theorem cplt7 : good2 (some 1) (some 0) = true := by decide +kernel
theorem cplt8 : good2 (some 1) (some 1) = true := by decide +kernel
theorem labs_even : (labs.all fun c => evN (tb c 6) (tb c 7) (tb c 8) (tb c 9) (tb c 10) (tb c 11)) = true := by decide +kernel
theorem labs_length : labs.length = 365 := by decide +kernel
/-- control: a list in the wrong order is refused -/
theorem chk_control : chkN 1 labs.reverse funs.reverse = false := by decide +kernel
#print axioms cplt8
end KagomeGap.Kagome.Tile
