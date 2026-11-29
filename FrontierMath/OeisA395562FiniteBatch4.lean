import FrontierMath.OeisA395562FiniteBatch3

namespace FrontierMath.OeisA395562

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedBatch16 : checkBatch 16 = true := by decide +kernel
theorem checkedBatch17 : checkBatch 17 = true := by decide +kernel
theorem checkedBatch18 : checkBatch 18 = true := by decide +kernel
theorem checkedBatch19 : checkBatch 19 = true := by decide +kernel

end FrontierMath.OeisA395562
