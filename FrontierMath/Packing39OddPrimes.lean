import Mathlib.Data.Nat.Basic

/-! Arithmetic of the fixed-point orbits in a 70-block packing on 39 points.
The combinatorial derivation of the hypotheses is in problems/packing-39-8-5. -/

namespace FrontierMath.Packing39

/-- An order at least eleven fixes the eight blocks through the deficient point. -/
theorem large_prime_fixed {p fixed through : ℕ} (hp : 11 ≤ p) (ht : through ≤ 8)
    (orbit : through % p = 8 % p) (neighbors : fixed = 1+6+4*through) : fixed = 39 := by
  rw [Nat.mod_eq_of_lt (by omega : through < p), Nat.mod_eq_of_lt (by omega : 8 < p)] at orbit
  omega

/-- Incidences with pointwise-fixed blocks exclude a nontrivial order-seven action. -/
theorem no_seven {fixed through ordinary blocks : ℕ} (moved : fixed < 39)
    (orbit : through % 7 = 8 % 7)
    (special : fixed = 1+6+4*through) (regular : fixed = 3+4*ordinary)
    (incidence : through+(fixed-1)*ordinary = 5*blocks) : False := by
  have h₁ : through = 1 := by omega
  have h₂ : fixed = 11 := by omega
  have h₃ : ordinary = 2 := by omega
  rw [h₁,h₂,h₃] at incidence
  omega

/-- Nineteen fixed points would each require five incident moving blocks. -/
theorem no_five {fixed through ordinary neighbors : ℕ}
    (moved : fixed < 39) (orbit : through % 5 = 8 % 5)
    (leave : neighbors ≤ 6) (leave_orbit : neighbors % 5 = 6 % 5)
    (special : fixed = 1+neighbors+4*through) (regular : fixed = 3+4*ordinary)
    (need : through = 3 → ordinary = 4 → 5*fixed ≤ 70) : False := by
  have h₁ : through = 3 := by omega
  have h₂ : fixed = 19 := by omega
  have h₃ : ordinary = 4 := by omega
  have enough := need h₁ h₃
  omega

end FrontierMath.Packing39
