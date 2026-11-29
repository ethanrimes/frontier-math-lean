import Mathlib.Tactic.Ring

/-! Polynomial elimination identities for the description-tree refinement of A336110
    stated in A401900 and in Voloshyn, arXiv:2611.11670v1, §3.7. -/
namespace FrontierMath.OeisA401900

variable {R : Type*} [CommRing R]

/-- Coefficients of the quadratic tree equation in the forest series. -/
def treeQuadratic (q z v x y : R) : R :=
  q * x^2 * (z*(1-x)-1) * y^2 + (q*x^2*v - (1-x))*y + (1-x)

def treeGradient (q z v x y : R) : R :=
  2 * q * x^2 * (z*(1-x)-1) * y + (q*x^2*v - (1-x))

/-- Coefficients of the quartic in the root-label variable x. -/
def treeCoeff4 (q z v : R) : R := q^2*v^2 - 4*q*z
def treeCoeff3 (q z v : R) : R := 2*q*v + 4*q*(2*z-1)
def treeCoeff2 (q z v : R) : R := 1 - 2*q*v - 4*q*(z-1)

def labelDiscriminant (q z v x : R) : R :=
  treeCoeff4 q z v * x^4 + treeCoeff3 q z v * x^3 +
    treeCoeff2 q z v * x^2 - 2*x + 1

theorem discriminant_square_identity (q z v x y : R) :
    labelDiscriminant q z v x =
      treeGradient q z v x y ^ 2 -
        4 * (q*x^2*(z*(1-x)-1)) * treeQuadratic q z v x y := by
  unfold labelDiscriminant treeCoeff4 treeCoeff3 treeCoeff2 treeGradient treeQuadratic
  ring

/-- The discriminant of a quartic with coefficients a through e. -/
def quarticDiscriminant (a b c d e : R) : R :=
  256*a^3*e^3 - 192*a^2*b*d*e^2 - 128*a^2*c^2*e^2
  + 144*a^2*c*d^2*e - 27*a^2*d^4 + 144*a*b^2*c*e^2
  - 6*a*b^2*d^2*e - 80*a*b*c^2*d*e + 18*a*b*c*d^3
  + 16*a*c^4*e - 4*a*c^3*d^2 - 27*b^4*e^2
  + 18*b^3*c*d*e - 4*b^3*d^3 - 4*b^2*c^3*e + b^2*c^2*d^2

/-- A formal double root forces the discriminant to vanish over any commutative ring. -/
theorem quartic_discriminant_zero_of_double_root {a b c d e x : R}
    (root : a*x^4+b*x^3+c*x^2+d*x+e=0)
    (derivative : 4*a*x^3+3*b*x^2+2*c*x+d=0) :
    quarticDiscriminant a b c d e = 0 := by
  have dEq : d = -4*a*x^3 - 3*b*x^2 - 2*c*x := by
    calc
      d = (-4*a*x^3 - 3*b*x^2 - 2*c*x) + (4*a*x^3+3*b*x^2+2*c*x+d) := by ring
      _ = _ := by rw [derivative, add_zero]
  rw [dEq] at root
  have eEq : e = 3*a*x^4+2*b*x^3+c*x^2 := by
    calc
      e = (3*a*x^4+2*b*x^3+c*x^2) +
          (a*x^4+b*x^3+c*x^2+(-4*a*x^3-3*b*x^2-2*c*x)*x+e) := by ring
      _ = _ := by rw [root, add_zero]
  rw [dEq, eEq]
  unfold quarticDiscriminant
  ring

/-- A common normalized equation in which the coefficient of q^0 is z(1-v). -/
def normalized (q z v : R) : R :=
  z*(1-v)
  + q*(v^2*(z^2-10*z+1) + v*(8*z^2+30*z-2) - 8*z^2-20*z+1)
  + q^2*(8*v^3*(z^2-4*z+1) - 8*v^2*(z-1)*(z^2+6*z-4)
    - 8*v*(z-1)^2*(2*z-5) + 16*(z-1)^3)
  + q^3*16*v^2*(z-1)^2*(v+z-1)^2

theorem tree_discriminant_normalized (q z v : R) :
    quarticDiscriminant (treeCoeff4 q z v) (treeCoeff3 q z v)
      (treeCoeff2 q z v) (-2) 1 = 256*q^3*normalized q z v := by
  unfold quarticDiscriminant treeCoeff4 treeCoeff3 treeCoeff2 normalized
  ring

/-- 256 times the GWW quartic of Voloshyn (3.10), using g2 = 2g and h2 = h^2. -/
def gwwScaled (u h2 g2 : R) : R :=
  16*g2^4 + 16*(1+u^2-h2)*g2^3
  + 4*((1-u^2)^2+2*(u^2-4)*h2+h2^2)*g2^2
  + 4*(-4*u^2*(1+u^2)+(u^2-1)*h2+5*h2^2)*g2
  - 4*u^2*(1+u^2)^2 - 4*u^2*(3*u^2-5)*h2
  + (1-12*u^2)*h2^2 - 4*h2^3

theorem gww_normalized (q z v : R) :
    gwwScaled (-z) (4*q*(1-z)^3) (2*q*(1-z)^2*v-z) =
      16*q*(1-z)^6*normalized q z v := by
  unfold gwwScaled normalized
  ring

theorem normalized_at_zero (z v : R) : normalized 0 z v = z*(1-v) := by
  unfold normalized
  simp


private def differenceCorrection (q z v w : R) : R :=
  (v+w)*(z^2-10*z+1) + (8*z^2+30*z-2)
  + q*(8*(v^2+v*w+w^2)*(z^2-4*z+1) - 8*(v+w)*(z-1)*(z^2+6*z-4)
    - 8*(z-1)^2*(2*z-5))
  + q^2*16*(z-1)^2*(v^3+v^2*w+v*w^2+w^3 +
      2*(z-1)*(v^2+v*w+w^2) + (z-1)^2*(v+w))

private theorem normalized_diff (q z v w : R) :
    normalized q z v - normalized q z w =
      (v-w)*(q*differenceCorrection q z v w-z) := by
  unfold normalized differenceCorrection
  ring

/-- The normalized equation has at most one root if z has nonzero residue
    modulo q. In formal power series this hypothesis follows by taking the
    constant coefficient. -/
theorem normalized_unique [IsDomain R] {q z v w : R}
    (residue : ∀ a : R, q*a ≠ z) (one : normalized q z v = 0)
    (two : normalized q z w = 0) : v = w := by
  have product : (v-w)*(q*differenceCorrection q z v w-z) = 0 := by
    rw [← normalized_diff, one, two, sub_zero]
  rcases mul_eq_zero.mp product with eq | bad
  · exact sub_eq_zero.mp eq
  · exact False.elim (residue _ (sub_eq_zero.mp bad))

end FrontierMath.OeisA401900
