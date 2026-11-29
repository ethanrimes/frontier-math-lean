import Std

/-! A divisor-pair computation of the abundance predicate for OEIS A401272. -/

namespace FrontierMath.A401272

/-- The divisors on or below the square root. For a positive input zero is
removed by the divisibility test. -/
def smallDivisors (n : Nat) : List Nat :=
  (List.range (n.sqrt + 1)).filter fun d => n % d == 0 && d != 0

/-- Each strict lower divisor contributes its complementary upper divisor.
A square root contributes only once. -/
def pairedDivisors (n : Nat) : List Nat :=
  let ds := smallDivisors n
  ds ++ (ds.filter fun d => d < n / d).map (n / ·)

def isAbundant (n : Nat) : Bool := 2 * n < (pairedDivisors n).sum

def Abundant (n : Nat) : Prop := isAbundant n = true

instance (n : Nat) : Decidable (Abundant n) := inferInstanceAs (Decidable (_ = true))

@[simp] theorem isAbundant_eq_true {n : Nat} : isAbundant n = true ↔ Abundant n := Iff.rfl

end FrontierMath.A401272
