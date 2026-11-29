import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An arithmetic certificate for excluding an order-three automorphism of a
32-block pair packing with block size five on 27 points. The translation from
the point and block orbits to the hypotheses is given in the companion note. -/
namespace FrontierMath.Packing27
open Finset

/-- Here f counts fixed points, a counts all-fixed blocks, and b counts
fixed blocks consisting of a moving triple and a pair of fixed points.
For each fixed point, r is its replication, and x and y count its two
kinds of incident fixed blocks. -/
theorem order_three_counts_impossible
    (f a b : ℕ) (r x y : Fin f → ℕ)
    (fixed_pos : 0 < f) (three : 3 ∣ f) (fixed_bound : f ≤ 9)
    (deficits : ∑ i, (6 - r i) = 2)
    (allfixed : ∑ i, x i = 5*a) (mixed : ∑ i, y i = 2*b)
    (pairs : 20*a + 2*b ≤ f*(f-1))
    (moving_triples : f + 3*b ≤ 27)
    (block_orbits : (a+b)%3 = 32%3)
    (fixed_inc : 6*f ≤ 34+4*a+b)
    (nonisolated : 2*b ≤ (∑ i, (if 0 < y i then 1 else 0)) *
      ((∑ i, (if 0 < y i then 1 else 0)) - 1))
    (local_counts : ∀ i, r i ≤ 6 ∧ x i + y i ≤ r i ∧
      (r i - x i - y i)%3 = 0 ∧ 4*x i + y i ≤ f-1 ∧
      3*y i + 4*(r i-x i-y i) ≤ 27-f) : False := by
  have fc : f = 3 ∨ f = 6 ∨ f = 9 := by omega
  rcases fc with rfl | rfl | rfl
  · have zero : ∀ i, x i = 0 := fun i => by have := local_counts i; omega
    have ha : a = 0 := by simp [zero] at allfixed; omega
    have hiso : ∀ i, (if 0 < y i then 1 else 0) ≤ 6-r i := by
      intro i
      have := local_counts i
      have := zero i
      split <;> omega
    have hi := Finset.sum_le_sum (s := univ) (fun i _ => hiso i)
    rw [deficits] at hi
    generalize (∑ i, if 0 < y i then 1 else 0) = k at hi nonisolated
    have hk : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hk with rfl|rfl|rfl <;> omega
  · have hx : ∀ i, x i ≤ 6-r i := by
      intro i
      have := local_counts i
      omega
    have hy : ∀ i, 3 ≤ y i + 3*(6-r i) := by
      intro i
      have := local_counts i
      omega
    have hxsum := Finset.sum_le_sum (s := univ) (fun i _ => hx i)
    rw [allfixed,deficits] at hxsum
    have hysum := Finset.sum_le_sum (s := univ) (fun i _ => hy i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum, mixed,deficits] at hysum
    simp at hysum
    omega
  · omega

end FrontierMath.Packing27
