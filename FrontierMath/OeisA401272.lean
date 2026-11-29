import FrontierMath.OeisA401272Divisors
import FrontierMath.OeisA401272Lower239
import FrontierMath.OeisA401272Bounds

namespace FrontierMath.A401272

/-- An abundant total expressible as a sum of n distinct abundant numbers.
The witnesses may be supplied in any order. -/
def Admissible (n total : Nat) : Prop :=
  ProperDivisorAbundant total ∧ ∃ xs : List Nat, xs.length = n ∧ xs.Nodup ∧
    (∀ x ∈ xs, ProperDivisorAbundant x) ∧ xs.sum = total

/-- The defining minimum in Bernard Schott's OEIS A401272, indexed from one. -/
def IsTerm (n total : Nat) : Prop :=
  0 < n ∧ Admissible n total ∧ ∀ s, Admissible n s → total ≤ s

private theorem admissible_iff_sorted {n total : Nat} :
    Admissible n total ↔ ∃ xs : List Nat, xs.length = n ∧ xs.Pairwise (· < ·) ∧
      (∀ x ∈ xs, Abundant x) ∧ Abundant xs.sum ∧ xs.sum = total := by
  constructor
  · rintro ⟨ht, xs, hlen, hnd, ha, hsum⟩
    have hp := List.mergeSort_perm xs (fun a b => decide (a ≤ b))
    refine ⟨xs.mergeSort, hp.length_eq.trans hlen, strict_mergeSort_of_nodup hnd, ?_, ?_,
      hp.sum_nat.trans hsum⟩
    · exact fun x hx => (abundant_iff_properDivisorAbundant x).mpr (ha x (hp.mem_iff.mp hx))
    · rw [hp.sum_nat, hsum]
      exact (abundant_iff_properDivisorAbundant total).mpr ht
  · rintro ⟨xs, hlen, hs, ha, ht, rfl⟩
    exact ⟨(abundant_iff_properDivisorAbundant _).mp ht, xs, hlen,
      hs.imp (fun h => Nat.ne_of_lt h), fun x hx => (abundant_iff_properDivisorAbundant x).mp
        (ha x hx), rfl⟩

/-- The 239th term is 118965. This compares the explicit construction to
every representation with 239 distinct abundant summands. -/
theorem term_239 : IsTerm 239 118965 := by
  refine ⟨by decide, admissible_iff_sorted.mpr ⟨witness239, witness239_length,
    witness239_sorted, witness239_all, witness239_abundant, witness239_sum⟩, ?_⟩
  intro s hs
  obtain ⟨xs, hlen, hsort, ha, hab, rfl⟩ := admissible_iff_sorted.mp hs
  exact no_smaller_at_239 xs hsort hlen ha hab

/-- Bernard Schott's least-odd-term question. The minimum is attained at
index 239 and is a lower bound for every odd term at every positive index. -/
theorem least_odd_term :
    IsTerm 239 118965 ∧ 118965 % 2 = 1 ∧
      ∀ n s, IsTerm n s → s % 2 = 1 → 118965 ≤ s := by
  refine ⟨term_239, by decide, ?_⟩
  intro n s ⟨hn, hs, hmin⟩ hodd
  obtain ⟨xs, hlen, hsort, ha, hab, rfl⟩ := admissible_iff_sorted.mp hs
  by_cases hsmall : n ≤ 238
  · obtain ⟨zs, hzs, haz, hlenz, habz, hlt⟩ := smaller_witness_below_239 hsort ha
      (by omega) (by omega) hab hodd
    have hb := hmin zs.sum (admissible_iff_sorted.mpr
      ⟨zs, hlenz.trans hlen, hzs, haz, habz, rfl⟩)
    omega
  · by_cases heq : n = 239
    · exact no_smaller_at_239 xs hsort (hlen.trans heq) ha hab
    · have := sum_ge_of_240 hsort ha (by omega)
      omega

end FrontierMath.A401272
