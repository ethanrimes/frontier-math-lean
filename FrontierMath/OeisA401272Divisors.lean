import FrontierMath.OeisA401272Abundance
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.List.Perm
import Lean.Elab.Tactic.Omega

namespace FrontierMath.A401272

/-- The textbook definition, by summing the proper divisors in their ordinary order. -/
def ProperDivisorAbundant (n : Nat) : Prop :=
  n < ((List.range n).filter fun d => d ∣ n).sum

private theorem le_sqrt_iff {d n : Nat} : d ≤ n.sqrt ↔ d * d ≤ n := by
  constructor
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le n)
  · intro h
    by_cases hd : d ≤ n.sqrt
    · exact hd
    · have h' : n.sqrt + 1 ≤ d := by omega
      have := Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt n) (Nat.mul_le_mul h' h')
      omega

private theorem mem_small {n d : Nat} (hn : 0 < n) :
    d ∈ smallDivisors n ↔ d ∣ n ∧ d * d ≤ n := by
  simp only [smallDivisors, List.mem_filter, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, Nat.lt_succ_iff, le_sqrt_iff]
  exact ⟨fun h => ⟨Nat.dvd_of_mod_eq_zero h.2.1, h.1⟩,
    fun h => ⟨h.2, Nat.mod_eq_zero_of_dvd h.1, Nat.ne_zero_of_lt (Nat.pos_of_dvd_of_pos h.1 hn)⟩⟩

private theorem mem_upper {n d : Nat} (hn : 0 < n) :
    d ∈ ((smallDivisors n).filter fun t => t < n / t).map (n / ·) ↔ d ∣ n ∧ n < d*d := by
  simp only [List.mem_map, List.mem_filter, mem_small hn, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨⟨ht, _⟩, hlt⟩, rfl⟩
    have heq := Nat.div_mul_cancel ht
    have hpos : 0 < n / t := by omega
    refine ⟨⟨t, heq.symm⟩, ?_⟩
    calc
      n = n / t * t := heq.symm
      _ < n / t * (n / t) := Nat.mul_lt_mul_of_pos_left hlt hpos
  · rintro ⟨hd, hbig⟩
    have hdp := Nat.pos_of_dvd_of_pos hd hn
    have hprod := Nat.div_mul_cancel hd
    have hlt : n / d < d := (Nat.div_lt_iff_lt_mul hdp).2 hbig
    have hsmall := Nat.mul_le_mul_left (n/d) (Nat.le_of_lt hlt)
    rw [hprod] at hsmall
    exact ⟨n/d, ⟨⟨⟨d, hprod.symm⟩, hsmall⟩, by rwa [Nat.div_div_self hd (by omega)]⟩,
      Nat.div_div_self hd (by omega)⟩

theorem pairedDivisors_perm {n : Nat} (hn : 0 < n) :
    (pairedDivisors n).Perm ((List.range (n + 1)).filter fun d => d ∣ n) := by
  have hnodup : (smallDivisors n).Nodup := List.nodup_range.filter _
  apply (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.filter _)).2
  · intro d
    simp only [pairedDivisors, List.mem_append, mem_small hn, mem_upper hn,
      List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => by
        have hd := h.elim And.left And.left
        exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hd⟩,
      fun ⟨_, hd⟩ => by
        by_cases hs : d*d ≤ n
        · exact .inl ⟨hd, hs⟩
        · exact .inr ⟨hd, by omega⟩⟩
  · refine List.nodup_append.mpr ⟨hnodup, ?_, ?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (hnodup.filter _)
      intro a b ha hb hab heq
      have hda := ((mem_small hn).mp (List.mem_filter.mp ha).1).1
      have hdb := ((mem_small hn).mp (List.mem_filter.mp hb).1).1
      have h := congrArg (n / ·) heq
      rw [Nat.div_div_self hda (by omega), Nat.div_div_self hdb (by omega)] at h
      exact hab h
    · intro a ha b hb heq
      have h₁ := ((mem_small hn).mp ha).2
      have h₂ := ((mem_upper hn).mp hb).2
      subst b
      omega

theorem abundant_iff_properDivisorAbundant (n : Nat) :
    Abundant n ↔ ProperDivisorAbundant n := by
  cases n with
  | zero => unfold ProperDivisorAbundant Abundant; decide
  | succ k =>
    have h := (pairedDivisors_perm (Nat.succ_pos k)).sum_nat
    rw [List.range_succ, List.filter_append] at h
    simp [Nat.dvd_refl, List.sum_append] at h
    simp only [Abundant, isAbundant, decide_eq_true_eq, ProperDivisorAbundant]
    omega

end FrontierMath.A401272
