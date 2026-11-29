import FrontierMath.OeisA397524Digits
import Mathlib.Data.Set.Finite.Basic

namespace FrontierMath.OeisA397524

/-- A family with the given digit-sum slope supplies infinitely many distinct witnesses. -/
theorem infinite_of_family (k : Nat → Nat) (hLast : ∀ u, k u % 10 = 5)
    (hSq : ∀ u, decimalDigitSum (k u ^ 2) = 158167 + 27945 * u)
    (hCube : ∀ u, decimalDigitSum (k u ^ 3) = 158167 + 27945 * u)
    (hFourth : ∀ u, decimalDigitSum (k u ^ 4) = 158167 + 27945 * u) :
    Set.Infinite {n : Nat | n % 10 ≠ 0 ∧
      (Nat.digits 10 (n ^ 2)).sum = (Nat.digits 10 (n ^ 3)).sum ∧
      (Nat.digits 10 (n ^ 2)).sum = (Nat.digits 10 (n ^ 4)).sum} := by
  have hi : Function.Injective k := by
    intro u v huv
    have hv := congrArg (fun n : Nat => decimalDigitSum (n ^ 2)) huv
    change decimalDigitSum (k u ^ 2) = decimalDigitSum (k v ^ 2) at hv
    rw [hSq u, hSq v] at hv
    omega
  apply (Set.infinite_range_of_injective hi).mono
  rintro n ⟨u, rfl⟩
  simp only [Set.mem_ofPred_eq, hLast u, ← decimalDigitSum_eq_sum_digits,
    hSq u, hCube u, hFourth u]
  decide

end FrontierMath.OeisA397524
