import FrontierMath.OeisA395562Rank

namespace FrontierMath.OeisA395562

open Finset

private noncomputable def ppIndicator (y : ℕ) : ℕ := by
  classical exact if PerfectPower y then 1 else 0

private def incidence (k y : ℕ) := if (Nat.nthRoot k y)^k=y then 1 else 0

private def primesFromFive (L : ℕ) := (Icc 5 L).filter Nat.Prime

private theorem local_bounds {x y : ℕ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    incidence 2 y ≤ ppIndicator y ∧
    incidence 2 y + incidence 3 y ≤ ppIndicator y + incidence 6 y ∧
    incidence 2 y + incidence 3 y + incidence 5 y ≤
      ppIndicator y + incidence 6 y + incidence 10 y + incidence 15 y ∧
    ppIndicator y + incidence 6 y ≤ incidence 2 y + incidence 3 y +
      ∑ p ∈ primesFromFive x.log2, incidence p y := by
  classical
  obtain ⟨b,e,hb,he,hbe,hl,h⟩ := exists_max_exponent hy
  have hpow (k : ℕ) (hk : 0 < k) : ((Nat.nthRoot k y)^k=y ↔ k ∣ e) :=
    (Nat.exists_pow_eq_iff' hk.ne').symm.trans (h _ hk)
  have hi (k : ℕ) (hk : 0 < k) : incidence k y = if k ∣ e then 1 else 0 := by
    simp only [incidence,hpow k hk]
  have hpp : PerfectPower y ↔ e ≠ 1 := by
    constructor
    · rintro ⟨r,_,k,hk,hry⟩
      have := Nat.le_of_dvd he ((h _ (by omega)).1 ⟨r,hry⟩)
      omega
    · exact fun hne => ⟨b,by omega,e,by omega,hbe⟩
  simp only [ppIndicator, hpp, hi 2 (by decide), hi 3 (by decide), hi 5 (by decide),
    hi 6 (by decide), hi 10 (by decide), hi 15 (by decide)]
  refine ⟨?_,?_,?_,?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · by_cases hsmall : 2 ∣ e ∨ 3 ∣ e ∨ e = 1
    · split_ifs <;> omega
    · have he' : e ≠ 1 := by omega
      let p := e.minFac
      have hp : Nat.Prime p := Nat.minFac_prime he'
      have hpd : p ∣ e := Nat.minFac_dvd e
      have hp2 := hp.two_le
      have hp4 : p ≠ 4 := by intro h4; exact (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
      have hp5 : 5 ≤ p := by
        by_contra! hbad
        have : p = 2 ∨ p = 3 := by omega
        rcases this with h2|h3
        · rw [h2] at hpd; exact hsmall (.inl hpd)
        · rw [h3] at hpd; exact hsmall (.inr (.inl hpd))
      have hm : p ∈ primesFromFive x.log2 := by
        apply mem_filter.mpr
        rw [Nat.log2_eq_log_two]
        exact ⟨mem_Icc.mpr ⟨hp5,(Nat.le_of_dvd he hpd).trans (hl.trans (Nat.log_mono_right hyx))⟩,hp⟩
      have ht := single_le_sum (f := fun k => incidence k y) (fun k _ => Nat.zero_le _) hm
      rw [hi _ (by omega), if_pos hpd] at ht
      split_ifs <;> omega

private theorem sum_pp {x : ℕ} (hx : 1 ≤ x) :
    1 + (∑ y ∈ Icc 2 x, ppIndicator y) = rank x := by
  classical
  rw [rank_eq_one_add hx]
  simp [ppIndicator,nontrivialPowers,sum_boole]

private theorem sum_incidence {k x : ℕ} (hk : 0 < k) :
    (∑ y ∈ Icc 2 x, incidence k y) = Nat.nthRoot k x - 1 := by
  simpa only [incidence,sum_boole,Nat.cast_id] using card_power_values x k hk

/-- Rank estimates by the union of squares and cubes, with fifth powers included
for the third estimate and all larger prime exponents for the last estimate. -/
theorem rank_bounds {x : ℕ} (hx : 1 ≤ x) :
    let R := fun k => Nat.nthRoot k x
    R 2 ≤ rank x ∧
    R 2 + R 3 ≤ rank x + R 6 ∧
    R 2 + R 3 + R 5 ≤ rank x + R 6 + R 10 + R 15 ∧
    rank x + R 6 ≤ R 2 + R 3 +
      ∑ p ∈ (Icc 5 x.log2).filter Nat.Prime, (R p - 1) := by
  dsimp only
  have bounds (y : ℕ) (hy : y ∈ Icc 2 x) := local_bounds (mem_Icc.mp hy).1 (mem_Icc.mp hy).2
  have h₁ := sum_le_sum fun y hy => (bounds y hy).1
  have h₂ := sum_le_sum fun y hy => (bounds y hy).2.1
  have h₃ := sum_le_sum fun y hy => (bounds y hy).2.2.1
  have h₄ := sum_le_sum fun y hy => (bounds y hy).2.2.2
  simp only [sum_add_distrib, sum_incidence (k := 2) (by decide), sum_incidence (k := 3) (by decide),
    sum_incidence (k := 5) (by decide),sum_incidence (k := 6) (by decide),
    sum_incidence (k := 10) (by decide),sum_incidence (k := 15) (by decide)] at h₁ h₂ h₃ h₄
  have ht : (∑ y ∈ Icc 2 x, ∑ p ∈ primesFromFive x.log2, incidence p y) =
      ∑ p ∈ (Icc 5 x.log2).filter Nat.Prime, (Nat.nthRoot p x-1) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    exact sum_incidence (mem_filter.mp hp).2.pos
  rw [ht] at h₄
  have hpp := sum_pp hx
  have pos (k : ℕ) (hk : 0 < k) : 1 ≤ Nat.nthRoot k x :=
    (Nat.le_nthRoot_iff hk.ne').2 (by simpa using hx)
  have := pos 2 (by decide)
  have := pos 3 (by decide)
  have := pos 5 (by decide)
  have := pos 6 (by decide)
  have := pos 10 (by decide)
  have := pos 15 (by decide)
  omega

end FrontierMath.OeisA395562
