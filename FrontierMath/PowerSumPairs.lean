import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FrontierMath.PowerSumPairs

/-- Count each unordered pair once by requiring its smaller element to come first.
    The equation itself forces the sum to be a positive integer. -/
def IsPowerSumPair (p : ℤ × ℤ) : Prop :=
  p.1 < p.2 ∧ ∃ e : ℕ, p.1 + p.2 = (2 : ℤ)^e

private theorem power_test (z : ℤ) :
    (∃ e : ℕ, z = (2 : ℤ)^e) ↔ z = (2 : ℤ)^(z.toNat.log2) := by
  constructor
  · rintro ⟨e, rfl⟩
    have h : ((2 : ℤ)^e).toNat = (2 : ℕ)^e := by
      calc
        ((2 : ℤ)^e).toNat = (((2 : ℕ)^e : ℕ) : ℤ).toNat :=
          congrArg Int.toNat (Int.natCast_pow 2 e).symm
        _ = (2 : ℕ)^e := Int.toNat_natCast _
    rw [h, Nat.log2_two_pow]
  · intro h
    exact ⟨z.toNat.log2, h⟩

instance (p : ℤ × ℤ) : Decidable (IsPowerSumPair p) :=
  decidable_of_iff (p.1 < p.2 ∧ p.1 + p.2 = (2 : ℤ)^((p.1 + p.2).toNat.log2))
    (and_congr_right fun _ => (power_test _).symm)

/-- The nested sum avoids materializing the whole Cartesian product. -/
def powerSumPairCount (S : Finset ℤ) : ℕ :=
  ∑ a ∈ S, ∑ b ∈ S, if IsPowerSumPair (a, b) then 1 else 0

theorem powerSumPairCount_eq_card (S : Finset ℤ) :
    powerSumPairCount S = ((S ×ˢ S).filter IsPowerSumPair).card := by
  unfold powerSumPairCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact (Finset.sum_product S S (fun p => if IsPowerSumPair p then 1 else 0)).symm

private def labels117 : List ℤ := [
  -111, -105, -103, -99, -97, -95, -93, -91, -89, -87, -85, -83, -81, -79,
  -77, -75, -73, -71, -69, -67, -65, -63, -61, -59, -57, -55, -53, -51,
  -49, -47, -45, -43, -41, -39, -37, -35, -33, -31, -29, -27, -25, -23,
  -21, -19, -17, -15, -13, -11, -9, -7, -5, -3, -1, 1, 3, 5,
  7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33,
  35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61,
  63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89,
  91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 119,
  121, 127, 129, 137, 143]

set_option maxRecDepth 4096 in
/-- Witness of 358 power-sum pairs among 117 distinct integers. -/
def witness117 : Finset ℤ :=
  ⟨(labels117 : Multiset ℤ), Multiset.coe_nodup.mpr
    (List.IsChain.pairwise (R := fun a b : ℤ => a < b) (l := labels117) (by decide)).nodup⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem witness117_counts : witness117.card = 117 ∧ powerSumPairCount witness117 = 358 := by
  decide +kernel

theorem exists_117_with_358_power_sum_pairs :
    ∃ S : Finset ℤ, S.card = 117 ∧ powerSumPairCount S = 358 :=
  ⟨witness117, witness117_counts⟩

private def labels248 : List ℤ := [
  -259, -243, -235, -231, -229, -227, -221, -219, -217, -215, -213, -211, -207, -205,
  -203, -201, -199, -197, -195, -193, -191, -189, -187, -185, -183, -181, -179, -177,
  -175, -173, -171, -169, -167, -165, -163, -161, -159, -157, -155, -153, -151, -149,
  -147, -145, -143, -141, -139, -137, -135, -133, -131, -129, -127, -125, -123, -121,
  -119, -117, -115, -113, -111, -109, -107, -105, -103, -101, -99, -97, -95, -93,
  -91, -89, -87, -85, -83, -81, -79, -77, -75, -73, -71, -69, -67, -65,
  -63, -61, -59, -57, -55, -53, -51, -49, -47, -45, -43, -41, -39, -37,
  -35, -33, -31, -29, -27, -25, -23, -21, -19, -17, -15, -13, -11, -9,
  -7, -5, -3, -1, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19,
  21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47,
  49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75,
  77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103,
  105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 129, 131,
  133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153, 155, 157, 159,
  161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187,
  189, 191, 193, 195, 197, 199, 201, 203, 205, 207, 209, 211, 213, 215,
  217, 219, 221, 223, 225, 227, 229, 231, 233, 235, 237, 239, 243, 245,
  247, 249, 251, 253, 259, 261, 263, 267, 275, 291]

set_option maxRecDepth 4096 in
/-- Witness of 885 power-sum pairs among 248 distinct integers. -/
def witness248 : Finset ℤ :=
  ⟨(labels248 : Multiset ℤ), Multiset.coe_nodup.mpr
    (List.IsChain.pairwise (R := fun a b : ℤ => a < b) (l := labels248) (by decide)).nodup⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem witness248_counts : witness248.card = 248 ∧ powerSumPairCount witness248 = 885 := by
  decide +kernel

theorem exists_248_with_885_power_sum_pairs :
    ∃ S : Finset ℤ, S.card = 248 ∧ powerSumPairCount S = 885 :=
  ⟨witness248, witness248_counts⟩

end FrontierMath.PowerSumPairs
