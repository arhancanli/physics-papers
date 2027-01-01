/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WindowLists

/-! # The finite lists behind the roof -/

namespace KagomeFront.Win

set_option maxRecDepth 100000 in
theorem roof0 : roofOK 0 0 2 [[1], [5]] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem roof1 : roofOK 1 1 1 [[1], [5]] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem roof2 : roofOK 2 2 1 [[1], [5]] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem roof3 : roofOK 3 2 1 [[]] = true := by decide +kernel

end KagomeFront.Win
