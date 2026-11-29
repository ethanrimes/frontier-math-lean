import Std

/-! Definitions for the first-occurrence question for OEIS A251758. -/

namespace FrontierMath.A251758

def candidate : Nat := 35336848261

def primeBasis : List Nat := [11, 13, 17, 19, 23, 29, 31, 37]

def factorProduct : List (Nat × Nat) → Nat
  | [] => 1
  | (p,e) :: fs => p ^ e * factorProduct fs

def factorDivisors : List (Nat × Nat) → List Nat
  | [] => [1]
  | (p,e) :: fs =>
    (List.range (e+1)).flatMap fun j => (factorDivisors fs).map fun d => p^j*d

def sortedDivisors (fs : List (Nat × Nat)) : List Nat :=
  (factorDivisors fs).mergeSort

def adjacentSum : List Nat → Nat
  | x :: y :: xs => x*y + adjacentSum (y :: xs)
  | _ => 0

end FrontierMath.A251758
