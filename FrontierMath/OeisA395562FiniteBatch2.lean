import FrontierMath.OeisA395562FiniteBatch1

namespace FrontierMath.OeisA395562

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedBatch08 : checkBatch 8 = true := by decide +kernel
theorem checkedBatch09 : checkBatch 9 = true := by decide +kernel
theorem checkedBatch10 : checkBatch 10 = true := by decide +kernel
theorem checkedBatch11 : checkBatch 11 = true := by decide +kernel

end FrontierMath.OeisA395562
