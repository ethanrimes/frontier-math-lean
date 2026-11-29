import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors

namespace FrontierMath.OeisA386776

private theorem fermat {p : ℕ} (hp : p.Prime) (a : ℕ) :
    a ^ p ≡ a [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow]
  induction a with
  | zero => simp [zero_pow hp.ne_zero]
  | succ a ih =>
    rw [Nat.cast_succ, add_pow_char, ih, one_pow]

/-- A complementary divisor to any prime factor satisfies the congruence. -/
theorem prime_complement {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) :
    d ^ d ≡ d ^ (d * p) [MOD d * p] := by
  have hp2 := hp.two_le
  have hleft := (fermat hp (d ^ (d - 1))).mul_right (d ^ (p - 1))
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add] at hleft
  have hmul : (d - 1) * p + (p - 1) = d * p - 1 := by
    rw [Nat.sub_mul, Nat.one_mul]
    have hle : p ≤ d * p := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (by omega : 1 ≤ d)
    omega
  rw [hmul] at hleft
  have hright : d ^ (d - 2) * d ^ p ≡ d ^ (d - 2) * d ^ 1 [MOD p] := by
    simpa only [Nat.pow_one] using (fermat hp d).mul_left (d ^ (d - 2))
  rw [← Nat.pow_add, ← Nat.pow_add] at hright
  rw [show d - 2 + p = d - 1 + (p - 1) by omega,
    show d - 2 + 1 = d - 1 by omega] at hright
  have h : d ^ 1 * d ^ (d - 1) ≡ d ^ 1 * d ^ (d * p - 1) [MOD d * p] := by
    simpa only [Nat.pow_one] using ((hleft.trans hright).symm).mul_left' d
  rw [← Nat.pow_add, ← Nat.pow_add,
    show 1 + (d - 1) = d by omega,
    show 1 + (d * p - 1) = d * p by
      have := Nat.mul_pos (by omega : 0 < d) hp.pos
      omega] at h
  exact h

/-- The divisors counted by A386776. -/
def qualifyingDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => d ^ d ≡ d ^ n [MOD n]

/-- The OEIS sequence A386776. -/
def sequence (n : ℕ) : ℕ := (qualifyingDivisors n).card

private theorem one_mem {n : ℕ} (hn : n ≠ 0) : 1 ∈ qualifyingDivisors n :=
  Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩, by simp [Nat.ModEq]⟩

private theorem self_mem {n : ℕ} (hn : n ≠ 0) : n ∈ qualifyingDivisors n :=
  Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩, Nat.ModEq.refl _⟩

theorem at_prime {n : ℕ} (h : n.Prime) : sequence n = 2 := by
  have hset : qualifyingDivisors n = {1, n} := by
    ext d
    constructor
    · intro hd
      have hdvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (Nat.dvd_prime h).1 hdvd
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact one_mem h.ne_zero
      · exact self_mem h.ne_zero
  simp [sequence, hset, h.ne_one.symm]

theorem at_composite {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) : 3 ≤ sequence n := by
  obtain ⟨p, hp, d, h⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  rw [Nat.mul_comm] at h
  have hd : 2 ≤ d := by
    by_cases h₂ : 2 ≤ d
    · exact h₂
    · have hd' : d = 0 ∨ d = 1 := by omega
      rcases hd' with rfl | rfl
      · simp at h
        omega
      · simp at h
        exact False.elim (hnp (h.symm ▸ hp))
  have hdp : d < n := by
    rw [h]
    calc
      d < d * 2 := by omega
      _ ≤ d * p := Nat.mul_le_mul_left _ hp.two_le
  have hdmem : d ∈ qualifyingDivisors n := by
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨⟨p, h⟩, by omega⟩, ?_⟩
    rw [h]
    exact prime_complement hp hd
  have hsub : ({1, d, n} : Finset ℕ) ⊆ qualifyingDivisors n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact one_mem (by omega)
    · exact hdmem
    · exact self_mem (by omega)
  have hcount : ({1, d, n} : Finset ℕ).card = 3 := by
    simp [show 1 ≠ d by omega, show 1 ≠ n by omega, show d ≠ n by omega]
  rw [← hcount]
  exact Finset.card_le_card hsub

/-- For every index greater than one, A386776 is two exactly at the primes. -/
theorem eq_two_iff_prime {n : ℕ} (hn : 2 ≤ n) : sequence n = 2 ↔ n.Prime := by
  refine ⟨?_, at_prime⟩
  intro h
  by_contra! hnp
  have hl := at_composite hn hnp
  omega

end FrontierMath.OeisA386776
