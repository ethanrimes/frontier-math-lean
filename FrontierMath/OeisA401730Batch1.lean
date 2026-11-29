import FrontierMath.OeisA401730Core

namespace FrontierMath.OeisA401730.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checkBatch4 : checkWith [(19, 510510)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch5 : checkWith [(19, 510510), (29, 223092870)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch6 : checkWith [(19, 510510), (23, 9699690)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch7 : checkWith [(19, 510510), (23, 9699690), (29, 223092870)] (primeWeights.drop 4) = true := by
  decide +kernel

end FrontierMath.OeisA401730.Certificate
