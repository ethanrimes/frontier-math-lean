import FrontierMath.OeisA401730Core

namespace FrontierMath.OeisA401730.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checkBatch12 : checkWith [(2, 1), (19, 510510)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch13 : checkWith [(2, 1), (19, 510510), (29, 223092870)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch14 : checkWith [(2, 1), (19, 510510), (23, 9699690)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch15 : checkWith [(2, 1), (19, 510510), (23, 9699690), (29, 223092870)] (primeWeights.drop 4) = true := by
  decide +kernel

end FrontierMath.OeisA401730.Certificate
