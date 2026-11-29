import FrontierMath.OeisA395562FiniteBatch2

namespace FrontierMath.OeisA395562

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedBatch12 : checkBatch 12 = true := by decide +kernel
theorem checkedBatch13 : checkBatch 13 = true := by decide +kernel
theorem checkedBatch14 : checkBatch 14 = true := by decide +kernel
theorem checkedBatch15 : checkBatch 15 = true := by decide +kernel

end FrontierMath.OeisA395562
