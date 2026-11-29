import FrontierMath.OeisA251758Defs
import Lean.Elab.Tactic.Omega

namespace FrontierMath.A251758

/-- The cross-multiplied telescoping bound for the reciprocal Euler product. -/
theorem euler_product_step {ps : List Nat} {a b : Nat}
    (hab : a ≤ b) (hs : ps.Pairwise (· < ·))
    (hr : ∀ p ∈ ps, a ≤ p ∧ p < b) :
    a * (ps.map (· + 1)).prod ≤ b * ps.prod := by
  induction ps generalizing a with
  | nil => simpa using hab
  | cons p ps ih =>
    have ⟨hap,hpb⟩ := hr p (by simp)
    have ht : ∀ t ∈ ps, p + 1 ≤ t ∧ t < b := fun t ht =>
      ⟨(List.pairwise_cons.mp hs).1 t ht, (hr t (by simp [ht])).2⟩
    have h := ih (a := p + 1) hpb (List.pairwise_cons.mp hs).2 ht
    simp only [List.map_cons, List.prod_cons]
    calc
      a * ((p + 1) * (ps.map (· + 1)).prod) ≤
          p * ((p + 1) * (ps.map (· + 1)).prod) := Nat.mul_le_mul_right _ hap
      _ ≤ p * (b * ps.prod) := Nat.mul_le_mul_left p h
      _ = b * (p * ps.prod) := by ac_rfl

/-- When every factor has exponent one, the divisor sum is the numerator
of the Euler product in the preceding lemma. -/
theorem squarefree_enum_sum (ps : List Nat) :
    (factorDivisors (ps.map fun p => (p,1))).sum = (ps.map (· + 1)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change ((List.range 2).flatMap (fun j => (factorDivisors
      (ps.map fun p => (p,1))).map (fun d => p^j*d))).sum = _
    have hsum (ds : List Nat) : (ds.map (p * ·)).sum = p * ds.sum := by
      induction ds with
      | nil => simp
      | cons d ds ih' => simp [ih', Nat.mul_add]
    simp [List.range_succ, hsum, ih, Nat.add_mul, Nat.add_comm]

/-- Insert into a decreasing list at the first entry at most the new entry. -/
def insertDesc (y : Nat) : List Nat → List Nat
  | [] => [y]
  | z :: zs => if z ≤ y then y :: z :: zs else z :: insertDesc y zs

private theorem insertDesc_bound {B y : Nat} (hy : y ≤ B) (xs : List Nat)
    (ht : ∀ z ∈ xs, z ≤ B) : ∀ z ∈ insertDesc y xs, z ≤ B := by
  induction xs with
  | nil => simpa [insertDesc] using hy
  | cons x xs ih =>
    have h₁ := ht x (by simp)
    have h₂ : ∀ z ∈ xs, z ≤ B := fun z hz => ht z (by simp [hz])
    by_cases hx : x ≤ y
    · simpa [insertDesc, hx, hy, h₁] using h₂
    · simpa [insertDesc, hx, h₁] using ih h₂

/-- In units of a common denominator, inserting the weight y after a
predecessor at most B raises the neighbor-product sum by at most B*y. -/
theorem insertDesc_step (xs : List Nat) {B x y : Nat}
    (hy : y ≤ x) (hx : x ≤ B) (ht : ∀ z ∈ xs, z ≤ B) :
    adjacentSum (x :: xs) ≤ adjacentSum (x :: insertDesc y xs) ∧
    adjacentSum (x :: insertDesc y xs) ≤ adjacentSum (x :: xs) + B*y := by
  induction xs generalizing x with
  | nil =>
    simpa [insertDesc, adjacentSum] using Nat.mul_le_mul_right y hx
  | cons z zs ih =>
    by_cases hz : z ≤ y
    · simp only [insertDesc, if_pos hz, adjacentSum]
      have h₁ := Nat.mul_le_mul_left x hz
      have h₂ := Nat.mul_le_mul_right z hy
      have h₃ := Nat.mul_le_mul_right y hx
      omega
    · have hh := ih (x := z) (by omega) (ht z (by simp))
          (fun w hw => ht w (by simp [hw]))
      simp only [insertDesc, if_neg hz, adjacentSum]
      omega

/-- The total cost of repeatedly inserting normalized divisor weights. -/
theorem insertDesc_many (ys xs : List Nat) (B : Nat)
    (hy : ∀ y ∈ ys, y ≤ B) (hx : ∀ x ∈ xs, x ≤ B) :
    adjacentSum (B :: xs) ≤ adjacentSum (B :: ys.foldr insertDesc xs) ∧
    adjacentSum (B :: ys.foldr insertDesc xs) ≤ adjacentSum (B :: xs) + B * ys.sum := by
  have hbounded (ws : List Nat) (hw : ∀ w ∈ ws, w ≤ B) :
      ∀ z ∈ ws.foldr insertDesc xs, z ≤ B := by
    induction ws with
    | nil => exact hx
    | cons w ws ih =>
      exact insertDesc_bound (hw w (by simp)) _ (ih (fun z hz => hw z (by simp [hz])))
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have ht : ∀ w ∈ ys, w ≤ B := fun w hw => hy w (by simp [hw])
    have ⟨h₁,h₂⟩ := ih ht
    have ⟨h₃,h₄⟩ := insertDesc_step (ys.foldr insertDesc xs) (hy y (by simp))
      (Nat.le_refl B) (hbounded ys ht)
    simp only [List.foldr_cons, List.sum_cons, Nat.mul_add]
    omega

/-- A step of height at most 1/p² that first crosses 1/(k+1) lands at a
reciprocal whose floor is exactly k. Fractions a/b and c/d denote the old
and new normalized sums, respectively. -/
theorem no_skip_at_crossing {a b c d k p : Nat} (hb : 0 < b) (hk : k < p)
    (hold : (k+1)*a ≤ b) (hcross : d < (k+1)*c)
    (hstep : p^2 * (b*c) ≤ p^2 * (a*d) + b*d) : d / c = k := by
  have hp : 0 < p^2 := Nat.pow_pos (by omega)
  have hc : 0 < c := Nat.pos_of_lt_mul_left hcross
  have hh : k * (k+1) ≤ p^2 := by
    simpa [Nat.pow_two] using Nat.mul_le_mul (by omega : k ≤ p) hk
  let z := (k+1)*p^2*b
  have hz : 0 < z := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hp) hb
  have bound : (k+1)*(p^2*(a*d)) ≤ p^2*(b*d) := by
    calc
      _ = p^2*((k+1)*a*d) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hold)
  have h : z * c ≤ (p^2 + (k+1))*(b*d) := by
    calc
      z*c = (k+1)*(p^2*(b*c)) := by dsimp [z]; ac_rfl
      _ ≤ (k+1)*(p^2*(a*d) + b*d) := Nat.mul_le_mul_left _ hstep
      _ ≤ _ := by
        rw [Nat.mul_add, Nat.add_mul (p^2) (k+1) (b*d)]
        exact Nat.add_le_add_right bound _
  have hcoef : k*(p^2+(k+1)) ≤ (k+1)*p^2 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hh _
  have hkc : k*c ≤ d := Nat.le_of_mul_le_mul_left (c := z) (by
    calc
      z*(k*c) = k*(z*c) := by ac_rfl
      _ ≤ k*((p^2+(k+1))*(b*d)) := Nat.mul_le_mul_left k h
      _ = (k*(p^2+(k+1)))*(b*d) := by ac_rfl
      _ ≤ ((k+1)*p^2)*(b*d) := Nat.mul_le_mul_right _ hcoef
      _ = z*d := by dsimp [z]; ac_rfl) hz
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hc).2 hcross))
    ((Nat.le_div_iff_mul_le hc).2 hkc)

end FrontierMath.A251758
