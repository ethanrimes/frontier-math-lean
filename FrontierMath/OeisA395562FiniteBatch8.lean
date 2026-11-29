import FrontierMath.OeisA395562FiniteBatch7

namespace FrontierMath.OeisA395562

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checkedBatch32 : checkBatch 32 = true := by decide +kernel
theorem checkedBatch33 : checkBatch 33 = true := by decide +kernel
theorem checkedBatch34 : checkBatch 34 = true := by decide +kernel
theorem checkedBatch35 : checkBatch 35 = true := by decide +kernel

end FrontierMath.OeisA395562
