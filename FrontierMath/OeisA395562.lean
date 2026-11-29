import FrontierMath.OeisA395562Index
import FrontierMath.OeisA395562RankBounds
import FrontierMath.OeisA395562Exclusion
import FrontierMath.OeisA395562Finite

namespace FrontierMath.OeisA395562

private theorem rootSum_four : rootSum 4 = 2 := by
  rw [rootSum_eq_exponents (x := 4) (cap := 2) (by decide) (by decide)]
  decide +kernel

private theorem rootSum_eightyone : rootSum 81 = 12 := by
  rw [rootSum_eq_exponents (x := 81) (cap := 6) (by decide) (by decide)]
  decide +kernel

/-- Exactly three perfect powers have rank equal to their sum of distinct
positive roots of exponents greater than one. -/
theorem fixed_values (x : ℕ) (hp : PerfectPower x) :
    rank x = rootSum x ↔ x=1 ∨ x=4 ∨ x=81 := by
  constructor
  · intro hf
    by_cases h₁ : x = 1
    · exact .inl h₁
    have hx : 2 ≤ x := by
      obtain ⟨b,hb,k,_,h⟩ := hp
      have := Nat.pow_pos hb (n := k)
      omega
    obtain ⟨b,e,hb,he,hx',_,hd⟩ := exists_maximal_power hx hp
    by_cases hsmall : x < 8
    · have heq : e = 2 := by
        by_contra! h
        have hle := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ e)).trans
          (Nat.pow_le_pow_left hb e)
        omega
      have hb' : b = 2 := by
        by_contra! h
        have := Nat.pow_le_pow_left (by omega : 3 ≤ b) 2
        subst e
        omega
      exact .inr (.inl (by simpa [hb',heq] using hx'.symm))
    let R := fun k => Nat.nthRoot k x
    have hs : IsFloorRoot x R := fun k hk =>
      ⟨Nat.pow_nthRoot_le_iff.mpr (.inl hk.ne'),Nat.lt_pow_nthRoot_add_one hk.ne' x⟩
    obtain ⟨h2,h3,h5,hu⟩ := rank_bounds (x := x) (by omega)
    have hdv := rootSum_eq_filter_dvd hx hd
    by_cases hlow : e < 4
    · exact False.elim (exclude_low_exponents (by omega : 8 ≤ x)
        (by omega : e=2 ∨ e=3) hs hdv h3 hf)
    by_cases large : cutoff e ≤ x.log2
    · exact False.elim (exclude_large_values hs hdv h2 h3 h5 hu large hf)
    · have hn : Nat.log 2 x < cutoff e := by rw [← Nat.log2_eq_log_two]; omega
      have hcut := ((Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : x ≠ 0)).1 hn).le
      rw [← hx'] at hcut hf ⊢
      exact .inr (.inr ((finite_fixed_points (by omega) hb hcut).1 hf))
  · rintro (rfl|rfl|rfl)
    · rw [rank_one,rootSum_one]
    · rw [rank_four,rootSum_four]
    · rw [rank_eightyone,rootSum_eightyone]

/-- The fixed indices of A395562, with the OEIS convention of indexing from one. -/
theorem fixed_points (n : ℕ) (hn : 0 < n) :
    sequence n = n ↔ n=1 ∨ n=2 ∨ n=12 :=
  fixed_indices_of_values fixed_values n hn

end FrontierMath.OeisA395562
