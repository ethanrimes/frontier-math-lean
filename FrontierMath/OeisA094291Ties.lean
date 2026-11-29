import FrontierMath.OeisA399306Max
import FrontierMath.OeisA081009Tie

namespace FrontierMath.OeisA094291

open FrontierMath.A399306

/-- The balanced off-diagonal maximum ties its diagonal neighbor exactly on A081009. -/
theorem tie_iff_fibonacci (n : ℕ) :
    DiagonalTie n ↔ ∃ k, n+1 = Nat.fib (4*k+3) :=
  (diagonalTie_iff n).trans (OeisA081009.tie_iff_fibonacci (n+1))

/-- The starred indices in A094291 are the union proposed by Hasler. -/
theorem starred_iff (n : ℕ) :
    (∃ j, IsOffPeak n j) ↔ NonSquareMaximum n ∨ ∃ k, n+1 = Nat.fib (4*k+3) := by
  rw [offPeak_iff_nonSquare_or_tie, tie_iff_fibonacci]

/-- The two classes in the union are disjoint. -/
theorem fibonacci_excludes_nonSquare {n k : ℕ} (h : n+1 = Nat.fib (4*k+3)) :
    ¬ NonSquareMaximum n :=
  tie_excludes_nonSquare ((tie_iff_fibonacci n).mpr ⟨k,h⟩)

end FrontierMath.OeisA094291
