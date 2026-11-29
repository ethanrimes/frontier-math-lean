import Lean.Elab.Tactic.Omega

namespace FrontierMath.LcmWindow

/-- The least common multiple of the integers from `n + 1` through `n + k`. -/
def block (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (block n k).lcm (n + k + 1)

theorem block_pos (n k : Nat) : 0 < block n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

/-- Universal property identifying the recursive block with the ordinary interval lcm. -/
theorem block_dvd_iff {n k D : Nat} :
    block n k ∣ D ↔ ∀ i < k, n + i + 1 ∣ D := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, Nat.lcm_dvd_iff, ih]
    constructor
    · rintro ⟨h, hlast⟩ i hi
      by_cases he : i = k
      · simpa [he] using hlast
      · exact h i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

theorem site_dvd {n k i : Nat} (hi : i < k) : n + i + 1 ∣ block n k :=
  block_dvd_iff.mp (Nat.dvd_refl _) i hi

private theorem gcd_block_dvd {a n k W : Nat} (ha : 0 < a)
    (h : ∀ j < k, a.gcd (n + j + 1) ∣ W) :
    a.gcd (block n k) ∣ W := by
  let g := a.gcd (block n k)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right a (block n k)
  change block n k = g * t at ht
  have htpos : 0 < t := by
    cases t with
    | zero => have := block_pos n k; simp [ht] at this
    | succ => omega
  have hall : block n k ∣ t * W := by
    apply block_dvd_iff.mpr
    intro j hj
    let b := n + j + 1
    have hgb : g.gcd b ∣ a.gcd b := Nat.dvd_gcd
      (Nat.dvd_trans (Nat.gcd_dvd_left g b) (Nat.gcd_dvd_left a (block n k)))
      (Nat.gcd_dvd_right g b)
    have hl : g.lcm b ∣ block n k := Nat.lcm_dvd (by exact ⟨t, ht⟩) (site_dvd hj)
    have hprod := Nat.mul_dvd_mul hl (Nat.dvd_trans hgb (h j hj))
    rw [Nat.lcm_mul_gcd, ht, Nat.mul_assoc] at hprod
    exact Nat.dvd_of_mul_dvd_mul_left hgpos hprod
  rw [ht, Nat.mul_comm g t] at hall
  exact Nat.dvd_of_mul_dvd_mul_left htpos hall

/-- The gcd of the two block LCMs divides the LCM of the full interval of possible
positive differences `m - n - k + 1, …, m - n + k - 1`. -/
theorem gcd_dvd_difference_window {n m k : Nat} (hsep : n + k ≤ m) :
    (block n k).gcd (block m k) ∣ block (m - n - k) (2 * k - 1) := by
  rw [Nat.gcd_comm (block n k) (block m k)]
  apply gcd_block_dvd (block_pos m k)
  intro i hi
  rw [Nat.gcd_comm (block m k) (n + i + 1)]
  apply gcd_block_dvd (Nat.succ_pos _)
  intro j hj
  have hdiff := Nat.dvd_sub (Nat.gcd_dvd_right (n + i + 1) (m + j + 1))
    (Nat.gcd_dvd_left (n + i + 1) (m + j + 1))
  have hsite : m + j + 1 - (n + i + 1) = m - n - k + (k + j - i - 1) + 1 := by
    omega
  rw [hsite] at hdiff
  exact Nat.dvd_trans hdiff (site_dvd (by omega : k + j - i - 1 < 2 * k - 1))

/-- The equal-LCM case of `gcd_dvd_difference_window`. -/
theorem dvd_difference_window {n m k : Nat} (hsep : n + k ≤ m)
    (heq : block n k = block m k) :
    block n k ∣ block (m - n - k) (2 * k - 1) := by
  have h := gcd_dvd_difference_window hsep
  rw [← heq, Nat.gcd_self] at h
  exact h

end FrontierMath.LcmWindow
