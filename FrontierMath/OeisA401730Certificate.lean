import FrontierMath.OeisA401730Batch0
import FrontierMath.OeisA401730Batch1
import FrontierMath.OeisA401730Batch2
import FrontierMath.OeisA401730Batch3

namespace FrontierMath.OeisA401730.Certificate

private theorem checkSupports_certificate : checkWith [] primeWeights = true := by
  delta primeWeights
  iterate 4
    all_goals apply checkWith_join
  · exact checkBatch0
  · exact checkBatch1
  · exact checkBatch2
  · exact checkBatch3
  · exact checkBatch4
  · exact checkBatch5
  · exact checkBatch6
  · exact checkBatch7
  · exact checkBatch8
  · exact checkBatch9
  · exact checkBatch10
  · exact checkBatch11
  · exact checkBatch12
  · exact checkBatch13
  · exact checkBatch14
  · exact checkBatch15

theorem checkBelow_sound (e : Nat → Nat)
    (hpe : ∀ x ∈ primeWeights, 0 < x.1 ∧ e x.1 < x.1)
    (hs : (build primeWeights e emptyStats).value < bound) :
    (build primeWeights e emptyStats).Valid :=
  checkBelow_sound_of checkSupports_certificate e hpe hs

end FrontierMath.OeisA401730.Certificate
