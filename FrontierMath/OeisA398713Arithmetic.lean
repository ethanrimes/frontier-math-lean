import Init.Data.Nat.Lemmas
import Init.Data.List.Nat.Range
import Lean.Elab.Tactic.Omega

namespace FrontierMath.A398713

set_option exponentiation.threshold 512

/-- Sum of the powers of two through `2^a`. -/
def sumTwoPowers : Nat → Nat
  | 0 => 1
  | a + 1 => sumTwoPowers a + 2^(a + 1)

theorem sumTwoPowers_add_one (a : Nat) :
    sumTwoPowers a + 1 = 2^(a + 1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    simp only [sumTwoPowers, Nat.pow_succ 2 (a + 1)]
    omega

/-- The arithmetic part of the witness formula for `2^a * p`.
The two divisor columns are `2^i` and `p * 2^i`, for `0 ≤ i ≤ a`. -/
theorem candidateEquation (n k a p : Nat)
    (h : n * (p + 1) = n * 2^(a + 1) + 2*k*a) :
    2 * (n * (2^a * p) + k) =
      n * (sumTwoPowers a * (p+1)) + k * (2*(a+1)) := by
  have hD := sumTwoPowers_add_one a
  rw [Nat.pow_succ] at hD h
  have h' := congrArg (n * ·) hD
  rw [Nat.mul_add, Nat.mul_one] at h'
  have h'' := congrArg (p * ·) h'
  rw [Nat.mul_add] at h''
  simp only [Nat.mul_add, Nat.mul_one] at h ⊢
  rw [show 2 * (n * (2^a * p)) = p * (n * (2^a * 2)) by ac_rfl]
  rw [show n * (sumTwoPowers a * p) = p * (n * sumTwoPowers a) by ac_rfl]
  rw [show k * (2 * a) = 2 * k * a by ac_rfl]
  rw [show k * 2 = 2 * k by ac_rfl]
  rw [show p * n = n * p by ac_rfl] at h''
  omega

theorem candidate83 :
    2 * (8 * (2^104 * (2^105 + 77)) + 3) =
      8 * (sumTwoPowers 104 * ((2^105 + 77) + 1)) + 3 * (2*(104+1)) :=
  candidateEquation 8 3 104 (2^105 + 77) (by decide)

theorem candidate56 :
    2 * (5 * (2^390 * (2^391 + 935)) + 6) =
      5 * (sumTwoPowers 390 * ((2^391 + 935) + 1)) + 6 * (2*(390+1)) :=
  candidateEquation 5 6 390 (2^391 + 935) (by decide)

theorem candidate21 :
    2 * (2 * (2^142 * (2^143 + 141)) + 1) =
      2 * (sumTwoPowers 142 * ((2^143 + 141) + 1)) + 1 * (2*(142+1)) :=
  candidateEquation 2 1 142 (2^143 + 141) (by decide)

/-- The positive divisors of a power of two times an odd prime. -/
theorem dvd_iff {p : Nat} (primeDivisors : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (a d : Nat) :
    d ∣ 2^a*p ↔ ∃ i, i ≤ a ∧ (d = 2^i ∨ d = 2^i*p) := by
  constructor
  · induction a generalizing d with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul]
      intro h
      exact ⟨0, Nat.le_refl _, by simpa using primeDivisors d h⟩
    | succ a ih =>
      rintro ⟨c, hc⟩
      have hprod : d*c = 2 * (2^a*p) := by
        rw [← hc, Nat.pow_succ]
        ac_rfl
      by_cases he : d % 2 = 0
      · have hd : d = 2 * (d/2) := by omega
        have hdiv : d/2 ∣ 2^a*p := by
          refine ⟨c, Nat.mul_left_cancel (by decide : 0 < 2) ?_⟩
          calc
            2 * (2^a*p) = d*c := hprod.symm
            _ = (2 * (d/2))*c := congrArg (· * c) hd
            _ = 2 * ((d/2)*c) := Nat.mul_assoc ..
        obtain ⟨i, hi, h | h⟩ := ih _ hdiv
        · exact ⟨i+1, by omega, Or.inl (by rw [hd, h, Nat.pow_succ, Nat.mul_comm])⟩
        · exact ⟨i+1, by omega, Or.inr (by rw [hd, h, Nat.pow_succ]; ac_rfl)⟩
      · have hrem : (d*c)%2 = 0 := by rw [hprod]; omega
        rw [Nat.mul_mod] at hrem
        have hd : d % 2 = 1 := by omega
        rw [hd, Nat.one_mul] at hrem
        have hc' : c = 2 * (c/2) := by omega
        have hdiv : d ∣ 2^a*p := by
          refine ⟨c/2, Nat.mul_left_cancel (by decide : 0 < 2) ?_⟩
          calc
            2 * (2^a*p) = d*c := hprod.symm
            _ = d*(2*(c/2)) := congrArg (d * ·) hc'
            _ = 2 * (d*(c/2)) := by ac_rfl
        obtain ⟨i, hi, h⟩ := ih _ hdiv
        exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Nat.dvd_trans (Nat.pow_dvd_pow _ hi) (Nat.dvd_mul_right _ _)
    · obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hi
      exact ⟨q, by rw [hq]; ac_rfl⟩

private def divisorColumns (a p : Nat) : List Nat :=
  ((List.range (a+1)).map (2^·)) ++ ((List.range (a+1)).map fun i => 2^i*p)

theorem divisorColumns_mem {a p d : Nat}
    (primeDivisors : ∀ e, e ∣ p → e = 1 ∨ e = p) :
    d ∈ divisorColumns a p ↔ d ∣ 2^a*p := by
  rw [dvd_iff primeDivisors, divisorColumns, List.mem_append]
  simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

private theorem powTwo_injective {i j : Nat} (h : 2^i = 2^j) : i = j := by
  rcases Nat.lt_trichotomy i j with hl | he | hg
  · exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hl) h)
  · exact he
  · exact False.elim (Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hg) h)

private theorem powTwo_ne_mul {p i j : Nat} (hp : 1 < p) (hodd : p % 2 = 1) :
    2^i ≠ 2^j * p := by
  intro h
  have hj : 0 < 2^j := Nat.pow_pos (by decide)
  by_cases hij : i ≤ j
  · have hle : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) hij
    have hlt : 2^j * 1 < 2^j * p := Nat.mul_lt_mul_of_pos_left hp hj
    omega
  · obtain ⟨t, ht⟩ : ∃ t, i = j + (t+1) := ⟨i-j-1, by omega⟩
    rw [ht, Nat.pow_add] at h
    have h' := Nat.mul_left_cancel hj h
    rw [Nat.pow_succ] at h'
    omega

private theorem divisorColumns_nodup (a p : Nat) (hp : 1 < p) (hodd : p % 2 = 1) :
    (divisorColumns a p).Nodup := by
  rw [divisorColumns, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    exact fun h he => h (powTwo_injective he)
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    exact fun h he => h (powTwo_injective (Nat.mul_right_cancel (by omega) he))
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact powTwo_ne_mul hp hodd

private theorem divisorColumn_sum (a p : Nat) :
    ((List.range (a+1)).map fun i => 2^i*p).sum = sumTwoPowers a * p := by
  induction a with
  | zero => simp [sumTwoPowers]
  | succ a ih =>
    rw [show a+1+1 = (a+1).succ by rfl, List.range_succ, List.map_append,
      List.sum_append]
    simp [ih, sumTwoPowers, Nat.add_mul]

private theorem divisorColumns_sum_length (a p : Nat) :
    (divisorColumns a p).sum = sumTwoPowers a * (p+1) ∧
    (divisorColumns a p).length = 2*(a+1) := by
  constructor
  · rw [divisorColumns, List.sum_append, divisorColumn_sum, Nat.mul_add, Nat.mul_one]
    have h := divisorColumn_sum a 1
    simp only [Nat.mul_one] at h
    rw [h, Nat.add_comm]
  · simp [divisorColumns, Nat.two_mul]

/-- The linear function `x ↦ n*x+k` is perfect at `m`.
The list enumerates every positive divisor once. -/
def LinearPerfect (n k m : Nat) : Prop :=
  0 < m ∧ ∃ divisors : List Nat,
    divisors.Nodup ∧ (∀ d, d ∈ divisors ↔ d ∣ m) ∧
    2*(n*m+k) = n*divisors.sum + k*divisors.length

theorem linearPerfect_two_pow_mul {n k a p : Nat}
    (hp : 1 < p) (hodd : p % 2 = 1)
    (primeDivisors : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (h : n * (p + 1) = n * 2^(a+1) + 2*k*a) :
    LinearPerfect n k (2^a*p) := by
  refine ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (by omega), divisorColumns a p,
    divisorColumns_nodup a p hp hodd, fun _ => divisorColumns_mem primeDivisors, ?_⟩
  rw [(divisorColumns_sum_length a p).1, (divisorColumns_sum_length a p).2]
  exact candidateEquation n k a p h

theorem linearPerfect83_of_prime
    (hp : ∀ d, d ∣ (2^105 + 77) → d = 1 ∨ d = (2^105 + 77)) :
    LinearPerfect 8 3 (2^104 * (2^105 + 77)) :=
  linearPerfect_two_pow_mul (by decide) (by decide) hp (by decide)

theorem linearPerfect56_of_prime
    (hp : ∀ d, d ∣ (2^391 + 935) → d = 1 ∨ d = (2^391 + 935)) :
    LinearPerfect 5 6 (2^390 * (2^391 + 935)) :=
  linearPerfect_two_pow_mul (by decide) (by decide) hp (by decide)

theorem linearPerfect21_of_prime
    (hp : ∀ d, d ∣ (2^143 + 141) → d = 1 ∨ d = (2^143 + 141)) :
    LinearPerfect 2 1 (2^142 * (2^143 + 141)) :=
  linearPerfect_two_pow_mul (by decide) (by decide) hp (by decide)

end FrontierMath.A398713
