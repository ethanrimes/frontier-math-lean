import FrontierMath.OeisA395562Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic

/-! Combine the floor-root comparisons with the rank bounds and exact roots. -/
namespace FrontierMath.OeisA395562

open Finset

private theorem floor_antitone {x : Nat} {root : Nat → Nat}
    (hroot : IsFloorRoot x root) {j k : Nat} (hj : 0 < j) (hjk : j ≤ k) :
    root k ≤ root j := by
  by_cases h : root k ≤ root j
  · exact h
  · have positive : 0 < root k := by omega
    have power := Nat.le_trans (Nat.pow_le_pow_left (by omega : root j + 1 ≤ root k) j)
      (Nat.pow_le_pow_right positive hjk)
    have low := (hroot k (by omega)).1
    have high := (hroot j hj).2
    exact False.elim (Nat.not_le_of_lt high (Nat.le_trans power low))

private theorem upper_from_tail {x : Nat} {root : Nat → Nat}
    (hroot : IsFloorRoot x root) {s exceptional : Finset Nat} {limit degree : Nat}
    (degreePos : 0 < degree) (range : s ⊆ Icc 1 limit)
    (small : ∀ k ∈ s, k < degree → k ∈ exceptional) :
    ∑ k ∈ s, root k ≤ (∑ k ∈ exceptional, root k) + limit * root degree := by
  let tail := s.filter (fun k => ¬ k < degree)
  have smallSum : ∑ k ∈ s with k < degree, root k ≤ ∑ k ∈ exceptional, root k :=
    Finset.sum_le_sum_of_subset (fun k h => small k (Finset.mem_filter.mp h).1
      (Finset.mem_filter.mp h).2)
  have tailCard : tail.card ≤ limit := by
    have h := Finset.card_le_card (show tail ⊆ Icc 1 limit from
      fun _ hk => range (Finset.mem_filter.mp hk).1)
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
  have tailSum : ∑ k ∈ tail, root k ≤ tail.card * root degree := by
    simpa using Finset.sum_le_card_nsmul tail root (root degree)
      (fun k hk => floor_antitone hroot degreePos
        (Nat.le_of_not_gt (Finset.mem_filter.mp hk).2))
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => k < degree) root]
  exact Nat.add_le_add smallSum (tailSum.trans (Nat.mul_le_mul_right _ tailCard))

private abbrev divisorIndices (limit e : Nat) : Finset Nat :=
  (Icc 2 limit).filter (fun k => k ∣ e)

private abbrev primeIndices (limit : Nat) : Finset Nat :=
  (Icc 5 limit).filter Nat.Prime

private theorem prime_upper {x : Nat} {root : Nat → Nat}
    (hroot : IsFloorRoot x root) {exceptional : Finset Nat} {degree : Nat}
    (degreePos : 0 < degree)
    (small : ∀ k ∈ primeIndices x.log2, k < degree → k ∈ exceptional) :
    ∑ k ∈ primeIndices x.log2, (root k - 1) ≤
      (∑ k ∈ exceptional, root k) + x.log2 * root degree := by
  refine (Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)).trans
    (upper_from_tail hroot degreePos ?_ small)
  intro k hk
  have bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
  exact Finset.mem_Icc.mpr ⟨by omega, bounds.2⟩

private theorem root_upper {x e : Nat} {root : Nat → Nat}
    (hroot : IsFloorRoot x root) {exceptional : Finset Nat} {degree : Nat}
    (degreePos : 0 < degree)
    (small : ∀ k ∈ divisorIndices x.log2 e, k < degree → k ∈ exceptional) :
    ∑ k ∈ divisorIndices x.log2 e, root k ≤
      (∑ k ∈ exceptional, root k) + x.log2 * root degree := by
  apply upper_from_tail hroot degreePos _ small
  intro k hk
  have bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
  exact Finset.mem_Icc.mpr ⟨by omega, bounds.2⟩

private theorem odd_roots {x e : Nat} {root : Nat → Nat} (hroot : IsFloorRoot x root)
    (he : ¬ 2 ∣ e) : ∑ k ∈ divisorIndices x.log2 e, root k ≤ x.log2 * root 3 := by
  simpa using root_upper hroot (exceptional := ∅) (degree := 3) (by decide) (e := e)
    (by
      intro k hk small
      obtain ⟨bounds, dvd⟩ := Finset.mem_filter.mp hk
      have : k = 2 := by
        have := (Finset.mem_Icc.mp bounds).1
        omega
      exact False.elim (he (this ▸ dvd)))

private theorem even_not_three_roots {x e : Nat} {root : Nat → Nat}
    (hroot : IsFloorRoot x root) (he : ¬ 3 ∣ e) :
    ∑ k ∈ divisorIndices x.log2 e, root k ≤
      root 2 + root 4 + root 5 + x.log2 * root 7 := by
  have h := root_upper hroot (exceptional := ({2, 4, 5} : Finset Nat)) (degree := 7)
    (by decide) (e := e) (by
      intro k hk small
      obtain ⟨bounds, dvd⟩ := Finset.mem_filter.mp hk
      have low := (Finset.mem_Icc.mp bounds).1
      have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl
      · simp
      · exact False.elim (he dvd)
      · simp
      · simp
      · exact False.elim (he (Nat.dvd_trans (by decide : 3 ∣ 6) dvd)))
  simpa [Finset.sum_insert, Nat.add_assoc] using h

private theorem twelve_roots {x e : Nat} {root : Nat → Nat} (hlog : 4 ≤ x.log2)
    (he : 12 ∣ e) :
    root 2 + root 3 + root 4 ≤ ∑ k ∈ divisorIndices x.log2 e, root k := by
  have bound : ∑ k ∈ ({2, 3, 4} : Finset Nat), root k ≤
      ∑ k ∈ divisorIndices x.log2 e, root k := by
    apply Finset.sum_le_sum_of_subset
    intro k hk
    have cases : k = 2 ∨ k = 3 ∨ k = 4 := by simpa using hk
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      omega
    · rcases cases with rfl | rfl | rfl <;> exact Nat.dvd_trans (by decide) he
  simpa [Finset.sum_insert, Nat.add_assoc] using bound

private theorem thirty_roots {x e : Nat} {root : Nat → Nat} (hlog : 6 ≤ x.log2)
    (he : 30 ∣ e) :
    root 2 + root 3 + root 5 + root 6 ≤ ∑ k ∈ divisorIndices x.log2 e, root k := by
  have bound : ∑ k ∈ ({2, 3, 5, 6} : Finset Nat), root k ≤
      ∑ k ∈ divisorIndices x.log2 e, root k := by
    apply Finset.sum_le_sum_of_subset
    intro k hk
    have cases : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 := by simpa using hk
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      omega
    · rcases cases with rfl | rfl | rfl | rfl <;> exact Nat.dvd_trans (by decide) he
  simpa [Finset.sum_insert, Nat.add_assoc] using bound

private theorem six_roots {x e : Nat} {root : Nat → Nat}
    (hroot : IsFloorRoot x root) (four : ¬ 4 ∣ e) (five : ¬ 5 ∣ e) :
    ∑ k ∈ divisorIndices x.log2 e, root k ≤
      root 2 + root 3 + root 6 + root 7 + root 9 + root 11 + x.log2 * root 13 := by
  have h := root_upper hroot (exceptional := ({2, 3, 6, 7, 9, 11} : Finset Nat))
    (degree := 13) (by decide) (e := e) (by
      intro k hk small
      obtain ⟨bounds, dvd⟩ := Finset.mem_filter.mp hk
      have low := (Finset.mem_Icc.mp bounds).1
      have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
          k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact False.elim (four dvd)
      · exact False.elim (five dvd)
      · simp
      · simp
      · exact False.elim (four (Nat.dvd_trans (by decide : 4 ∣ 8) dvd))
      · simp
      · exact False.elim (five (Nat.dvd_trans (by decide : 5 ∣ 10) dvd))
      · simp
      · exact False.elim (four (Nat.dvd_trans (by decide : 4 ∣ 12) dvd)))
  simpa [Finset.sum_insert, Nat.add_assoc] using h

private theorem exponent_six_roots {x : Nat} {root : Nat → Nat} :
    ∑ k ∈ divisorIndices x.log2 6, root k ≤ root 2 + root 3 + root 6 := by
  have bound : ∑ k ∈ divisorIndices x.log2 6, root k ≤
      ∑ k ∈ ({2, 3, 6} : Finset Nat), root k := by
    apply Finset.sum_le_sum_of_subset
    intro k hk
    obtain ⟨bounds, dvd⟩ := Finset.mem_filter.mp hk
    have low := (Finset.mem_Icc.mp bounds).1
    have high := Nat.le_of_dvd (by decide : 0 < 6) dvd
    have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;>
      first | (simp; done) | exact False.elim ((by decide : ¬ _ ∣ 6) dvd)
  simpa [Finset.sum_insert, Nat.add_assoc] using bound

private theorem primes_until_eleven {x : Nat} {root : Nat → Nat} (hroot : IsFloorRoot x root) :
    ∑ k ∈ primeIndices x.log2, (root k - 1) ≤ root 5 + root 7 + x.log2 * root 11 := by
  have h := prime_upper hroot (exceptional := ({5, 7} : Finset Nat)) (degree := 11)
    (by decide) (by
      intro k hk small
      obtain ⟨bounds, prime⟩ := Finset.mem_filter.mp hk
      have low := (Finset.mem_Icc.mp bounds).1
      have cases : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (simp; done) | exact False.elim ((by decide : ¬ Nat.Prime _) prime))
  simpa [Finset.sum_insert, Nat.add_assoc] using h

private theorem primes_until_nineteen {x : Nat} {root : Nat → Nat} (hroot : IsFloorRoot x root) :
    ∑ k ∈ primeIndices x.log2, (root k - 1) ≤
      root 5 + root 7 + root 11 + root 13 + root 17 + x.log2 * root 19 := by
  have h := prime_upper hroot (exceptional := ({5, 7, 11, 13, 17} : Finset Nat))
    (degree := 19) (by decide) (by
      intro k hk small
      obtain ⟨bounds, prime⟩ := Finset.mem_filter.mp hk
      have low := (Finset.mem_Icc.mp bounds).1
      have cases : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
          k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        first | (simp; done) | exact False.elim ((by decide : ¬ Nat.Prime _) prime))
  simpa [Finset.sum_insert, Nat.add_assoc] using h

/-- Given the rank comparisons and the divisor expression for the exact roots,
    none of the unbounded branches contains an equality. -/
theorem exclude_large_values {x e rankX sumX : Nat} {root : Nat → Nat}
    (hroot : IsFloorRoot x root)
    (sum_eq : sumX = ∑ k ∈ divisorIndices x.log2 e, root k)
    (lowerTwo : root 2 ≤ rankX)
    (lowerThree : root 2 + root 3 ≤ rankX + root 6)
    (lowerFive : root 2 + root 3 + root 5 ≤ rankX + root 6 + root 10 + root 15)
    (upper : rankX + root 6 ≤ root 2 + root 3 + ∑ k ∈ primeIndices x.log2, (root k - 1))
    (large : (if e = 6 then 48 else if e % 2 ≠ 0 then 42 else if e % 3 ≠ 0 then 36
      else if e % 4 = 0 then 42 else if e % 5 = 0 then 54 else 72) ≤ x.log2) :
    rankX ≠ sumX := by
  subst sumX
  by_cases exponentSix : e = 6
  · subst e
    have comparison := exponent_six_root_bound (by simpa using large) hroot
    have rootHi := exponent_six_roots (root := root) (x := x)
    omega
  simp only [if_neg exponentSix] at large
  by_cases even : 2 ∣ e
  · by_cases three : 3 ∣ e
    · by_cases four : 4 ∣ e
      · have hm : 42 ≤ x.log2 := by
          simpa [Nat.dvd_iff_mod_eq_zero.mp even, Nat.dvd_iff_mod_eq_zero.mp three,
            Nat.dvd_iff_mod_eq_zero.mp four] using large
        have twelveDvd : 12 ∣ e :=
          (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd three four
        have rootLo := twelve_roots (root := root) (x := x) (by omega) twelveDvd
        have rankHi := primes_until_eleven hroot
        have comparison := twelve_root_bound hm hroot
        rw [Nat.add_mul, Nat.one_mul] at comparison
        omega
      · by_cases five : 5 ∣ e
        · have hm : 54 ≤ x.log2 := by
            simpa [Nat.dvd_iff_mod_eq_zero.mp even, Nat.dvd_iff_mod_eq_zero.mp three,
              Nat.dvd_iff_mod_eq_zero.not.mp four, Nat.dvd_iff_mod_eq_zero.mp five] using large
          have sixDvd : 6 ∣ e :=
            (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd even three
          have thirtyDvd : 30 ∣ e :=
            (by decide : Nat.Coprime 5 6).mul_dvd_of_dvd_of_dvd five sixDvd
          have rootLo := thirty_roots (root := root) (x := x) (by omega) thirtyDvd
          have rankHi := primes_until_nineteen hroot
          have comparison := thirty_not_four_root_bound hm hroot
          rw [Nat.add_mul, Nat.one_mul] at comparison
          omega
        · have hm : 72 ≤ x.log2 := by
            simpa [Nat.dvd_iff_mod_eq_zero.mp even, Nat.dvd_iff_mod_eq_zero.mp three,
              Nat.dvd_iff_mod_eq_zero.not.mp four, Nat.dvd_iff_mod_eq_zero.not.mp five] using large
          have rootHi := six_roots hroot four five
          have comparison := six_not_four_or_five_root_bound hm hroot
          rw [Nat.add_mul, Nat.one_mul] at comparison
          omega
    · have hm : 36 ≤ x.log2 := by
        simpa [Nat.dvd_iff_mod_eq_zero.mp even, Nat.dvd_iff_mod_eq_zero.not.mp three] using large
      have rootHi := even_not_three_roots hroot three
      have comparison := even_not_three_root_bound hm hroot
      rw [Nat.add_mul, Nat.one_mul] at comparison
      omega
  · have hm : 42 ≤ x.log2 := by
      simpa [Nat.dvd_iff_mod_eq_zero.not.mp even] using large
    have rootHi := odd_roots hroot even
    have comparison := odd_root_bound hm hroot
    rw [Nat.add_mul, Nat.one_mul] at comparison
    omega

/-- The square and cube branches are already excluded above the small value 4. -/
theorem exclude_low_exponents {x e rankX sumX : Nat} {root : Nat → Nat}
    (hx : 8 ≤ x) (he : e = 2 ∨ e = 3)
    (hroot : IsFloorRoot x root)
    (sum_eq : sumX = ∑ k ∈ divisorIndices x.log2 e, root k)
    (lowerThree : root 2 + root 3 ≤ rankX + root 6) :
    rankX ≠ sumX := by
  have lowerRoot {b k : Nat} (hk : 0 < k) (h : b ^ k ≤ x) : b ≤ root k := by
    by_cases le : b ≤ root k
    · exact le
    · have aux := Nat.pow_le_pow_left (by omega : root k + 1 ≤ b) k
      have bad := (hroot k hk).2
      omega
  have le := floor_antitone hroot (j := 2) (k := 3) (by decide) (by decide)
  have gap : root 6 < root 3 := by
    by_cases small : root 6 < 2
    · have big : 2 ≤ root 3 := lowerRoot (by decide) hx
      omega
    · have p : (root 6 ^ 2)^3 ≤ x := by
        rw [← Nat.pow_mul]
        exact (hroot 6 (by decide)).1
      have lower : root 6 ^ 2 ≤ root 3 := lowerRoot (by decide) p
      have growth := Nat.mul_lt_mul_of_pos_left (by omega : 1 < root 6) (by omega : 0 < root 6)
      rw [Nat.mul_one, ← Nat.pow_two] at growth
      omega
  have smallSum : sumX ≤ root e := by
    rw [sum_eq]
    have comparison : ∑ k ∈ divisorIndices x.log2 e, root k ≤ ∑ k ∈ ({e} : Finset Nat), root k := by
      apply Finset.sum_le_sum_of_subset
      intro k hk
      obtain ⟨bounds, dvd⟩ := Finset.mem_filter.mp hk
      have low := (Finset.mem_Icc.mp bounds).1
      have high := Nat.le_of_dvd (by omega : 0 < e) dvd
      rcases he with he | he
      · have eq : k = e := by omega
        simp [eq]
      · have cases : k = 2 ∨ k = e := by omega
        rcases cases with eq | eq
        · subst k
          subst e
          exact False.elim ((by decide : ¬ 2 ∣ 3) dvd)
        · simp [eq]
    simpa using comparison
  rcases he with he | he <;> rw [he] at smallSum <;> omega

end FrontierMath.OeisA395562
