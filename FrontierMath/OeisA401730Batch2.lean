import FrontierMath.OeisA401730Core

namespace FrontierMath.OeisA401730.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checkBatch8 : checkWith [(2, 1)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch9 : checkWith [(2, 1), (29, 223092870)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch10 : checkWith [(2, 1), (23, 9699690)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch11 : checkWith [(2, 1), (23, 9699690), (29, 223092870)] (primeWeights.drop 4) = true := by
  decide +kernel

end FrontierMath.OeisA401730.Certificate
