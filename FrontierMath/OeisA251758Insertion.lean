import Init.Data.Rat.Lemmas
import Lean.Elab.Tactic.Omega

namespace FrontierMath.A251758

def reciprocalProduct (u v : Nat) : Rat := 1 / ((u : Rat) * (v : Rat))

private theorem scale_reciprocal {x y z : Rat} (h : x * y ≠ 0) :
    (1 / (x * y)) * (x * y * z) = z := by
  rw [← Rat.mul_assoc, Rat.div_mul_cancel h, Rat.one_mul]

/-- Inserting a divisor between two neighbors strictly increases the reciprocal sum.
The increase is at most the reciprocal product involving its predecessor. -/
theorem reciprocal_insertion_bounds {u y v : Nat}
    (hu : 0 < u) (huy : u < y) (hyv : y < v) :
    reciprocalProduct u v < reciprocalProduct u y + reciprocalProduct y v ∧
    reciprocalProduct u y + reciprocalProduct y v ≤
      reciprocalProduct u v + reciprocalProduct u y := by
  have uPos : 0 < (u : Rat) := Rat.natCast_lt_natCast.mpr hu
  have yPos : 0 < (y : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_trans hu huy)
  have vPos : 0 < (v : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_trans (Nat.lt_trans hu huy) hyv)
  let P := (u : Rat) * y * v
  have Ppos : 0 < P := Rat.mul_pos (Rat.mul_pos uPos yPos) vPos
  have scaleUY : reciprocalProduct u y * P = (v : Rat) :=
    scale_reciprocal (Ne.symm (Rat.ne_of_lt (Rat.mul_pos uPos yPos)))
  have scaleYV : reciprocalProduct y v * P = (u : Rat) := by
    unfold P reciprocalProduct
    rw [Rat.mul_assoc (u : Rat) y v, Rat.mul_comm (u : Rat) (y * v)]
    exact scale_reciprocal (Ne.symm (Rat.ne_of_lt (Rat.mul_pos yPos vPos)))
  have scaleUV : reciprocalProduct u v * P = (y : Rat) := by
    unfold P reciprocalProduct
    rw [Rat.mul_assoc (u : Rat) y v, Rat.mul_comm (y : Rat) v, ← Rat.mul_assoc (u : Rat) v y]
    exact scale_reciprocal (Ne.symm (Rat.ne_of_lt (Rat.mul_pos uPos vPos)))
  constructor
  · apply (Rat.mul_lt_mul_right Ppos).mp
    rw [Rat.add_mul, scaleUV, scaleUY, scaleYV, ← Rat.natCast_add]
    exact Rat.natCast_lt_natCast.mpr (by omega)
  · apply Rat.le_of_mul_le_mul_right ?_ Ppos
    rw [Rat.add_mul, Rat.add_mul, scaleUV, scaleUY, scaleYV]
    rw [Rat.add_comm (y : Rat)]
    apply Rat.add_le_add_left.mpr
    exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt huy)

private theorem reciprocalProduct_pos {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < reciprocalProduct u v := by
  have uPos : 0 < (u : Rat) := Rat.natCast_lt_natCast.mpr hu
  have vPos : 0 < (v : Rat) := Rat.natCast_lt_natCast.mpr hv
  unfold reciprocalProduct
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.mul_pos uPos vPos)

private theorem reciprocalProduct_antitone_left {p a x : Nat}
    (hp : 0 < p) (hpa : p ≤ a) (hx : 0 < x) :
    reciprocalProduct a x ≤ reciprocalProduct p x := by
  have pPos : 0 < (p : Rat) := Rat.natCast_lt_natCast.mpr hp
  have aPos : 0 < (a : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le hp hpa)
  have xPos : 0 < (x : Rat) := Rat.natCast_lt_natCast.mpr hx
  let P := (p : Rat) * x * a
  have Ppos : 0 < P := Rat.mul_pos (Rat.mul_pos pPos xPos) aPos
  have scalePX : reciprocalProduct p x * P = (a : Rat) :=
    scale_reciprocal (Ne.symm (Rat.ne_of_lt (Rat.mul_pos pPos xPos)))
  have scaleAX : reciprocalProduct a x * P = (p : Rat) := by
    unfold P reciprocalProduct
    rw [Rat.mul_assoc (p : Rat) x a, Rat.mul_comm (p : Rat) (x * a),
      Rat.mul_comm (x : Rat) a]
    exact scale_reciprocal (Ne.symm (Rat.ne_of_lt (Rat.mul_pos aPos xPos)))
  apply Rat.le_of_mul_le_mul_right ?_ Ppos
  rw [scaleAX, scalePX]
  exact Rat.natCast_le_natCast.mpr hpa

/-- Sum the reciprocal products of adjacent entries. -/
def adjacentReciprocal : List Nat → Rat
  | a :: b :: xs => reciprocalProduct a b + adjacentReciprocal (b :: xs)
  | _ => 0

private def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertSorted x ys

/-- Inserting a fresh divisor above the first entry of the list increases the
sum by at most the reciprocal product with any positive lower bound on that
first entry. -/
theorem adjacentReciprocal_insert_bounds {p x : Nat} (hp : 0 < p) (ys : List Nat)
    {a : Nat} (hpa : p ≤ a) (hax : a < x)
    (hs : (a :: ys).Pairwise (· < ·)) (hfresh : x ∉ ys) :
    adjacentReciprocal (a :: ys) < adjacentReciprocal (a :: insertSorted x ys) ∧
    adjacentReciprocal (a :: insertSorted x ys) ≤
      adjacentReciprocal (a :: ys) + reciprocalProduct p x := by
  have hx : 0 < x := Nat.lt_trans (Nat.lt_of_lt_of_le hp hpa) hax
  induction ys generalizing a with
  | nil =>
    simp only [insertSorted, adjacentReciprocal, Rat.add_zero, Rat.zero_add]
    exact ⟨reciprocalProduct_pos (Nat.lt_of_lt_of_le hp hpa) hx,
      reciprocalProduct_antitone_left hp hpa hx⟩
  | cons b bs ih =>
    by_cases hxb : x < b
    · have bounds := reciprocal_insertion_bounds (Nat.lt_of_lt_of_le hp hpa) hax hxb
      simp only [insertSorted, if_pos hxb, adjacentReciprocal] at *
      constructor
      · rw [← Rat.add_assoc]
        exact Rat.add_lt_add_right.mpr bounds.1
      · calc
          _ = (reciprocalProduct a x + reciprocalProduct x b) +
              adjacentReciprocal (b :: bs) := (Rat.add_assoc ..).symm
          _ ≤ (reciprocalProduct a b + reciprocalProduct a x) +
              adjacentReciprocal (b :: bs) := Rat.add_le_add_right.mpr bounds.2
          _ = (reciprocalProduct a b + adjacentReciprocal (b :: bs)) +
              reciprocalProduct a x := by
                rw [Rat.add_assoc, Rat.add_comm (reciprocalProduct a x), ← Rat.add_assoc]
          _ ≤ _ := Rat.add_le_add_left.mpr (reciprocalProduct_antitone_left hp hpa hx)
    · have hab := (List.pairwise_cons.mp hs).1 b List.mem_cons_self
      have hbx : b < x := by
        have hne : x ≠ b := fun heq => hfresh (heq ▸ List.mem_cons_self)
        omega
      have bounds := ih (Nat.le_trans hpa (Nat.le_of_lt hab)) hbx
        (List.pairwise_cons.mp hs).2 (fun hm => hfresh (List.mem_cons_of_mem _ hm))
      simp only [insertSorted, if_neg hxb, adjacentReciprocal]
      constructor
      · exact Rat.add_lt_add_left.mpr bounds.1
      · rw [Rat.add_assoc]
        exact Rat.add_le_add_left.mpr bounds.2

end FrontierMath.A251758
