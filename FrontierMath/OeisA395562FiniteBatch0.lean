import FrontierMath.OeisA395562FiniteData

namespace FrontierMath.OeisA395562

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedBatch00 : checkBatch 0 = true := by decide +kernel
theorem checkedBatch01 : checkBatch 1 = true := by decide +kernel
theorem checkedBatch02 : checkBatch 2 = true := by decide +kernel
theorem checkedBatch03 : checkBatch 3 = true := by decide +kernel

end FrontierMath.OeisA395562
