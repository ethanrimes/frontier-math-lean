import FrontierMath.OeisA399306Interval
import FrontierMath.OeisA399306Max
import FrontierMath.OeisA399306Greedy
import Mathlib.Analysis.Real.Sqrt

namespace FrontierMath.OeisA399306

open FrontierMath.OeisA094350
open FrontierMath.A399306

private noncomputable def s : ℝ := Real.sqrt 5
private noncomputable def t : ℝ := (s-1)/2
private noncomputable def alpha : ℝ := s/5

private theorem constants :
    2<s ∧ s<9/4 ∧ 0<t ∧ 0<alpha ∧ t<1 ∧ t^2+t=1 ∧
    (1+2*t)*alpha=1 ∧ 8*t<5 ∧ t*alpha=(5-s)/10 := by
  have hs : s^2=5 := Real.sq_sqrt (by norm_num)
  have hspos : 0 ≤ s := Real.sqrt_nonneg _
  have lo : 2 < s := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤2+s by linarith)]
  have hi : s < 9/4 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤s+9/4 by linarith)]
  unfold t alpha
  refine ⟨lo,hi,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

/-- Exact interval test for membership in the nonsquare-maximum sequence. -/
theorem nonSquare_iff_interval (n : ℕ) :
    NonSquareMaximum n ↔ ∃ y : ℕ, 0 < (y:ℝ)-t*alpha*(n+1) ∧
      5*((y:ℝ)-t*alpha*(n+1)) ≤ 2 := by
  obtain ⟨lo,hi,_,_,_,_,_,_,prod⟩ := constants
  have hs : s^2=5 := Real.sq_sqrt (by norm_num)
  rw [prod]
  constructor
  · intro h
    obtain ⟨y,hy,h2,hl,hu⟩ := gap_of_nonSquareMaximum _ h
    obtain ⟨ha,hb⟩ := interval_of_gap hs lo hy h2 hl hu
    exact ⟨y, by simpa using ha, by simpa using hb.le⟩
  · rintro ⟨y,ha,hb⟩
    by_cases hq : 2 ≤ n+1
    · obtain ⟨hy,h2,hl,hu⟩ := gap_of_interval hs lo (by linarith) hq
        (y:=y) (by simpa using ha) (by simpa using hb)
      exact nonSquareMaximum_of_gap n y hy h2 hl hu
    · have hn : n=0 := by omega
      subst n
      simp only [Nat.cast_zero, zero_add, mul_one] at ha hb
      have a : 0 < (y:ℝ) := by linarith
      have b : (y:ℝ) < 1 := by linarith
      have : 0 < y := by exact_mod_cast a
      have : y < 1 := by exact_mod_cast b
      omega

/-- The conjectured inclusion, for every Lucas digit expansion in the
stated suffix classes. Leading zero padding covers short representations. -/
theorem lucas_odd_subset (ds : List Bool) {k : ℕ}
    (h : OddSuffix (ds ++ List.replicate k false)) :
    NonSquareMaximum (lucasValue ds) := by
  obtain ⟨_,_,ht,ha,_,hq,hi,hs,_⟩ := constants
  exact (nonSquare_iff_interval _).2 (lucas_padded_suffix_gap ht ha hq hi hs h)

/-- Complete suffix classification, for every valid minimal Lucas expansion.
The displayed word is read with its most significant digit first. -/
theorem nonSquare_iff_written_suffix {ds : List Bool} (h : NoAdjacent ds)
    (low : ds[0]?.getD false = true → ds[1]?.getD false = false ∧ ds[2]?.getD false = false) :
    NonSquareMaximum (lucasValue ds) ↔ WrittenSuffix ds.reverse := by
  obtain ⟨_,_,ht,ha,ht1,hq,hi,hs,_⟩ := constants
  exact (nonSquare_iff_interval _).trans (gap_iff_written ht ha ht1 hq hi hs h low)

/-- An index belongs to A094350 exactly for the stated written endings
of its own greedy Lucas representation. -/
theorem nonsquare_maximum_iff_greedy_suffix (n : ℕ) :
    NonSquareMaximum n ↔ WrittenSuffix (greedyLucas n).reverse := by
  have h := nonSquare_iff_written_suffix (greedyLucas_noAdjacent n) (greedyLucas_lowRule n)
  rwa [(greedyLucas_spec n).2] at h

/-- The literal deletion test defining A399306 implies membership in A094350. -/
theorem a399306_subset_a094350 {n : ℕ} (h : SourceLucasOdd n) : NonSquareMaximum n := by
  obtain ⟨k,hword⟩ := source_lucas_odd_padded h
  simpa only [(greedyLucas_spec n).2] using lucas_odd_subset (greedyLucas n) hword

end FrontierMath.OeisA399306
