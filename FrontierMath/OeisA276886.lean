import FrontierMath.OeisA094291Ties
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

namespace FrontierMath.OeisA276886

open FrontierMath.A399306

noncomputable def slope : ℝ := (5 + Real.sqrt 5) / 2

/-- Positive integers outside all differences of distinct-index terms of the
Beatty sequence, including its term at zero. Such differences telescope the
consecutive first differences in Kimberling's sums-complement definition. -/
def InSumsComplement (n : ℕ) : Prop :=
  0 < n ∧ ∀ a k : ℕ, 0 < k → ⌊slope * (a+k : ℕ)⌋ - ⌊slope * a⌋ ≠ (n : ℤ)

private lemma slope_facts : 3 < slope ∧ slope^2 - 5*slope + 5 = 0 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5:ℝ)
  unfold slope
  constructor <;> nlinarith

private lemma separates {q y : ℝ} (hy : 1 ≤ y) (hq : 2*y ≤ q)
    (hl : (q-2*y)^2 ≤ y*(q-y)) (hu : y*(q-y) ≤ (q-2*y+1)^2) :
    slope*(y-1) ≤ q-2 ∧ q ≤ slope*y := by
  obtain ⟨hr,he⟩ := slope_facts
  have factor (s t : ℝ) :
      (s-slope*t)*(s-(5-slope)*t) = (s-2*t)^2-t*(s-t) := by
    nlinarith only [congrArg (fun z : ℝ => z*t^2) he]
  have prev : (y-1)*(q-y-1) ≤ (q-2*y)^2 := by
    by_cases h : q+2 ≤ 4*y
    · nlinarith only [hu,h]
    · have h₁ : 0 ≤ q-4*y+2 := by linarith
      have h₂ : 0 ≤ q-y-1 := by linarith
      nlinarith only [mul_nonneg h₁ h₂, sq_nonneg (y-1)]
  have divide (s t : ℝ) (ho : 0 < t) (hh : 2*t ≤ s) : 0 < s-(5-slope)*t := by
    nlinarith only [mul_pos (sub_pos.mpr hr) ho, hh]
  constructor
  · by_cases h : y=1
    · rw [h]; linarith
    have hypos := lt_of_le_of_ne hy (Ne.symm h)
    have hp := divide (q-2) (y-1) (by linarith) (by linarith)
    by_contra! hn
    have hm := mul_neg_of_neg_of_pos (sub_neg.mpr hn) hp
    rw [factor] at hm
    nlinarith only [prev,hm]
  · have hp := divide q y (by linarith) hq
    by_contra! hn
    have hm := mul_pos (sub_pos.mpr hn) hp
    rw [factor] at hm
    nlinarith only [hl,hm]

theorem offPeak_mem {n j : ℕ} (h : IsOffPeak n j) : InSumsComplement n := by
  obtain ⟨hl,hu⟩ := bounds_of_offPeak h
  have hsize := h.1
  have ht : 2*(j+1) ≤ n+1 := by omega
  have hy : j+1 ≤ n+1 := by omega
  have cast_lo : ((n:ℝ)+1-2*(j+1))^2 ≤ (j+1)*(n+1-(j+1) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub ht, Nat.cast_sub hy,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using (show (((n+1-2*(j+1))^2 : ℕ):ℝ) ≤
      (((j+1)*(n+1-(j+1)) : ℕ):ℝ) by exact_mod_cast hl)
  have cast_hi : ((j:ℝ)+1)*(n+1-(j+1)) ≤ (n+1-2*(j+1)+1 : ℝ)^2 := by
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub ht, Nat.cast_sub hy,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      (show (((j+1)*(n+1-(j+1)) : ℕ):ℝ) ≤ (((n+1-2*(j+1)+1)^2 : ℕ):ℝ) by exact_mod_cast hu)
  obtain ⟨prev,next⟩ := separates (q:=(n:ℝ)+1) (y:=(j:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    (by exact_mod_cast ht) cast_lo cast_hi
  have hr : 0 ≤ slope := by linarith [slope_facts.1]
  refine ⟨by omega,?_⟩
  intro a k _ heq
  rcases le_or_gt k j with hk | hk
  · have hu' := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ j by exact_mod_cast hk) hr
    have hcmp : slope*(a+k : ℕ) ≤ slope*a+((n:ℤ)-1 : ℤ) := by
      push_cast
      nlinarith only [hu', prev]
    have hf := Int.floor_mono hcmp
    rw [Int.floor_add_intCast] at hf
    omega
  · have hstep : j+1 ≤ k := by omega
    have hl' := mul_le_mul_of_nonneg_left (show (j:ℝ)+1 ≤ k by exact_mod_cast hstep) hr
    have hcmp : slope*a+((n:ℤ)+1 : ℤ) ≤ slope*(a+k : ℕ) := by
      push_cast
      nlinarith only [hl', next]
    have hf := Int.floor_mono hcmp
    rw [Int.floor_add_intCast] at hf
    omega

theorem proposed_inclusion {n : ℕ}
    (h : NonSquareMaximum n ∨ ∃ r, n+1 = Nat.fib (4*r+3)) : InSumsComplement n := by
  obtain ⟨j,hj⟩ := (OeisA094291.starred_iff n).mpr h
  exact offPeak_mem hj

end FrontierMath.OeisA276886
