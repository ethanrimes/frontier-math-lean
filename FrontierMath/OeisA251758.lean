import FrontierMath.OeisA251758Basis
import FrontierMath.OeisA251758Certificate
import FrontierMath.OeisA251758Factors
import FrontierMath.OeisA251758Order

/-! The first occurrence of 8 in OEIS A251758. -/

namespace FrontierMath.A251758

theorem GoodFactors.sortedDivisors_eq {fs : List (Nat × Nat)} (hg : GoodFactors fs) :
    sortedDivisors fs = divisorsList (factorProduct fs) := by
  refine sorted_eq_of_mem ?_ (divisorsList_strict _) ?_
  · have hle : (sortedDivisors fs).Pairwise (· ≤ ·) := by
      simpa [sortedDivisors] using
        (List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
          (fun a b c hab hbc =>
            decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
          (fun a b => by simpa using Nat.le_total a b) (factorDivisors fs))
    have hperm : (sortedDivisors fs).Perm (factorDivisors fs) :=
      List.mergeSort_perm _ _
    have hne := List.nodup_iff_pairwise_ne.mp (hperm.nodup_iff.mpr hg.nodup_factorDivisors)
    exact (hle.and hne).imp fun ⟨hl, hn⟩ => Nat.lt_of_le_of_ne hl hn
  · intro d
    rw [sortedDivisors, List.mem_mergeSort, hg.mem_factorDivisors d,
      mem_divisorsList hg.factorProduct_pos]

private theorem zip_of_maps (fs : List (Nat × Nat)) :
    (fs.map Prod.fst).zip (fs.map Prod.snd) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [ih]

private theorem zip_take_length (ps es : List Nat) :
    (ps.take es.length).zip es = ps.zip es := by
  induction es generalizing ps with
  | nil => simp
  | cons e es ih => cases ps <;> simp [ih]

private theorem rough_prime_ge_eleven {n p : Nat}
    (hsmall : ∀ d : Nat, 1 < d → d ≤ 7 → ¬ d ∣ n)
    (hp : FactorPrime p) (hpn : p ∣ n) : 11 ≤ p := by
  by_cases hlarge : 11 ≤ p
  · exact hlarge
  · have hgt : 7 < p := by
      by_cases hle : p ≤ 7
      · exact False.elim (hsmall p hp.1 hle hpn)
      · omega
    have cases_p : p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases cases_p with rfl | rfl | rfl
    · have := hp.2 2 (by decide)
      omega
    · have := hp.2 3 (by decide)
      omega
    · have := hp.2 2 (by decide)
      omega

/-- Replace the prime bases by the least possible ones without decreasing the
normalized consecutive-divisor sum. -/
theorem exists_compressed {n : Nat} (hn : 0 < n) (hlimit : n < candidate)
    (hsmall : ∀ d : Nat, 1 < d → d ≤ 7 → ¬ d ∣ n) :
    ∃ es : List Nat, es.length ≤ 8 ∧ (∀ e ∈ es, 0 < e ∧ e ≤ 10) ∧
      factorProduct (primeBasis.zip es) < candidate ∧
      AlignedLE (sortedDivisors (primeBasis.zip es)) (divisorsList n) := by
  obtain ⟨fs, hg, hnfs⟩ := exists_goodFactors n hn
  let ps := fs.map Prod.fst
  let es := fs.map Prod.snd
  have hzip : ps.zip es = fs := zip_of_maps fs
  have hlen : ps.length = es.length := by simp [ps, es]
  have hp : ∀ p ∈ ps, 11 ≤ p ∧ (∀ d, d ∣ p → d = 1 ∨ d = p) := by
    intro p hpm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hpm
    obtain ⟨hprime, _, hdvd⟩ := hg.site hf
    have hdvdn : f.1 ∣ n := hnfs ▸ hdvd
    exact ⟨rough_prime_ge_eleven hsmall hprime hdvdn, hprime.2⟩
  have hps : ps.length < 8 := num_primes_lt_eight ps hg.primes_sorted hp n
    (hnfs ▸ hg.prod_primes_le) hlimit
  have hes : ∀ e ∈ es, 0 < e ∧ e ≤ 10 := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨hprime, hpos, hdvd⟩ := hg.site hf
    have hdvdn : f.1 ∣ n := hnfs ▸ hdvd
    exact ⟨hpos, exponent_le_ten n f.1 f.2
      (rough_prime_ge_eleven hsmall hprime hdvdn) (hnfs ▸ hg.power_le hf) hlimit⟩
  have htake : (primeBasis.take ps.length).length = ps.length := by
    simp [List.length_take, primeBasis, Nat.min_eq_left (by omega : ps.length ≤ 8)]
  have halign : AlignedLE (primeBasis.take ps.length) ps := by
    apply AlignedLE.of_get htake
    intro i hi hip
    rw [List.getElem_take]
    exact primeBasis_get_le ps hg.primes_sorted hp i hip (by simp [primeBasis]; omega)
  have ⟨ha, hprod⟩ := aligned_factorization halign es
  rw [hlen, zip_take_length, hzip] at ha hprod
  have hsorted := alignedLE_mergeSort ha
  change AlignedLE (sortedDivisors (primeBasis.zip es)) (sortedDivisors fs) at hsorted
  rw [hg.sortedDivisors_eq, hnfs] at hsorted
  exact ⟨es, by omega, hes, Nat.lt_of_le_of_lt (hnfs ▸ hprod) hlimit, hsorted⟩

theorem GoodFactors.value_eq {fs : List (Nat × Nat)} (hg : GoodFactors fs) :
    a (factorProduct fs) = (factorProduct fs)^2 / adjacentSum (sortedDivisors fs) := by
  rw [a, hg.sortedDivisors_eq]

/-- The defining expression in the upstream Formal Conjectures statement. -/
theorem a_eq_source_formula (n : Nat) :
    a n =
      let ds := (List.range (n + 1)).filter (· ∣ n)
      let s := ((ds.zip ds.tail).map fun (d, e) => d * e).sum
      if s = 0 then 0 else n ^ 2 / s := by
  rw [a, adjacentSum_eq_zip, divisorsList]
  dsimp only
  split
  · simp_all
  · rfl

/-- The primorial quotient gives 8. -/
theorem candidate_value : a candidate = 8 := by
  have hg : GoodFactors candidateFactors := by
    unfold candidateFactors
    apply goodFactors_zip_basis
    simp
  exact (congrArg a candidate_product.symm).trans (hg.value_eq.trans candidate_quotient)

/-- The least integer at least 2 whose A251758 value is 8 is
35336848261 = 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37. -/
theorem first_occurrence :
    (2 ≤ candidate ∧ a candidate = 8) ∧
      ∀ n : Nat, 2 ≤ n → a n = 8 → candidate ≤ n := by
  refine ⟨⟨by decide, candidate_value⟩, ?_⟩
  intro n htwo ha
  by_cases hresult : candidate ≤ n
  · exact hresult
  · have hn : 0 < n := by omega
    have hlimit : n < candidate := by omega
    have hsmall : ∀ d : Nat, 1 < d → d ≤ 7 → ¬ d ∣ n := by
      intro d hd1 hd7 hdvd
      have hle := a_le_divisor hn hdvd hd1
      omega
    obtain ⟨es, hlen, he, hprod, halign⟩ := exists_compressed hn hlimit hsmall
    have hg := goodFactors_zip_basis fun e hem => (he e hem).1
    have hb := compressed_bound hlen he hprod
    rw [hg.sortedDivisors_eq] at hb halign
    exact False.elim (a_ne_eight_of_nine_bound
      (nine_mul_adjacent_le_of_smaller_divisors hg.factorProduct_pos hn halign hb) ha)

end FrontierMath.A251758
