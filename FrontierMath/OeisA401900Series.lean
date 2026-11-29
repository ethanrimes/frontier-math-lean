import FrontierMath.OeisA401900
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.NormNum

/-! Uniqueness of the normalized A401900 branch over formal power series. -/
namespace FrontierMath.OeisA401900

open PowerSeries

/-- Any two formal power series satisfying the normalized polynomial
    over the coefficient field agree, provided the marker z is nonzero. -/
theorem formal_branch_unique {K : Type*} [Field K] {z : K} (hz : z ≠ 0)
    {v w : PowerSeries K}
    (hv : normalized PowerSeries.X (PowerSeries.C z) v = 0)
    (hw : normalized PowerSeries.X (PowerSeries.C z) w = 0) :
    v = w := by
  apply normalized_unique (q := PowerSeries.X) (z := PowerSeries.C z) _ hv hw
  intro a eq
  have residue := congrArg (PowerSeries.constantCoeff (R := K)) eq
  exact hz (by simpa only [map_mul, PowerSeries.constantCoeff_X, zero_mul,
    PowerSeries.constantCoeff_C] using residue.symm)

/-- Once the tree series yields its double root, the OEIS and tree
    formal branches agree. The nonzero marker and its complement are
    used before any specialization of the resulting coefficients. -/
theorem compare_formal_branches {K : Type*} [Field K] [CharZero K] {z : K}
    (hz : z ≠ 0) (hz1 : z ≠ 1) {v w x : PowerSeries K}
    (root : labelDiscriminant PowerSeries.X (PowerSeries.C z) v x = 0)
    (derivative :
      4 * treeCoeff4 PowerSeries.X (PowerSeries.C z) v * x^3 +
      3 * treeCoeff3 PowerSeries.X (PowerSeries.C z) v * x^2 +
      2 * treeCoeff2 PowerSeries.X (PowerSeries.C z) v * x - 2 = 0)
    (gww : gwwScaled (-(PowerSeries.C z)) (4*PowerSeries.X*(1-PowerSeries.C z)^3)
      (2*PowerSeries.X*(1-PowerSeries.C z)^2*w-PowerSeries.C z) = 0) :
    v = w := by
  let q : PowerSeries K := PowerSeries.X
  let Z : PowerSeries K := PowerSeries.C z
  have qnz : q ≠ 0 := PowerSeries.X_ne_zero
  have znz : 1-Z ≠ 0 := by
    intro eq
    have atzero := congrArg (PowerSeries.constantCoeff (R := K)) eq
    have hzEq : 1-z = 0 := by simpa [Z] using atzero
    exact hz1 (sub_eq_zero.mp hzEq).symm
  have disc : quarticDiscriminant (treeCoeff4 q Z v) (treeCoeff3 q Z v)
      (treeCoeff2 q Z v) (-2) 1 = 0 := by
    apply quartic_discriminant_zero_of_double_root (x := x)
    · simpa [labelDiscriminant, q, Z, sub_eq_add_neg] using root
    · simpa [q, Z, sub_eq_add_neg] using derivative
  rw [tree_discriminant_normalized] at disc
  have standard : gwwScaled (-Z) (4*q*(1-Z)^3) (2*q*(1-Z)^2*w-Z) = 0 := gww
  rw [gww_normalized] at standard
  have n256 : (256 : PowerSeries K) ≠ 0 := by
    intro eq
    have atzero := congrArg (PowerSeries.constantCoeff (R := K)) eq
    simp only [map_ofNat] at atzero
    norm_num at atzero
  have n16 : (16 : PowerSeries K) ≠ 0 := by
    intro eq
    have atzero := congrArg (PowerSeries.constantCoeff (R := K)) eq
    simp only [map_ofNat] at atzero
    norm_num at atzero
  apply formal_branch_unique hz
  · exact (mul_eq_zero.mp disc).resolve_left (mul_ne_zero n256 (pow_ne_zero _ qnz))
  · exact (mul_eq_zero.mp standard).resolve_left
      (mul_ne_zero (mul_ne_zero n16 qnz) (pow_ne_zero _ znz))

end FrontierMath.OeisA401900
