import FrontierMath.OeisA401730Core

namespace FrontierMath.OeisA401730.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checkBatch0 : checkWith [] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch1 : checkWith [(29, 223092870)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch2 : checkWith [(23, 9699690)] (primeWeights.drop 4) = true := by
  decide +kernel

theorem checkBatch3 : checkWith [(23, 9699690), (29, 223092870)] (primeWeights.drop 4) = true := by
  decide +kernel

end FrontierMath.OeisA401730.Certificate
