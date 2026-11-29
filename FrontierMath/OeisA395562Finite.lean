import FrontierMath.OeisA395562FiniteBatch10

open scoped BigOperators

namespace FrontierMath.OeisA395562

private theorem batch_checked (i : ℕ) (hi : i < 42) : checkBatch i = true := by
  match i with
  | 0 => exact checkedBatch00
  | 1 => exact checkedBatch01
  | 2 => exact checkedBatch02
  | 3 => exact checkedBatch03
  | 4 => exact checkedBatch04
  | 5 => exact checkedBatch05
  | 6 => exact checkedBatch06
  | 7 => exact checkedBatch07
  | 8 => exact checkedBatch08
  | 9 => exact checkedBatch09
  | 10 => exact checkedBatch10
  | 11 => exact checkedBatch11
  | 12 => exact checkedBatch12
  | 13 => exact checkedBatch13
  | 14 => exact checkedBatch14
  | 15 => exact checkedBatch15
  | 16 => exact checkedBatch16
  | 17 => exact checkedBatch17
  | 18 => exact checkedBatch18
  | 19 => exact checkedBatch19
  | 20 => exact checkedBatch20
  | 21 => exact checkedBatch21
  | 22 => exact checkedBatch22
  | 23 => exact checkedBatch23
  | 24 => exact checkedBatch24
  | 25 => exact checkedBatch25
  | 26 => exact checkedBatch26
  | 27 => exact checkedBatch27
  | 28 => exact checkedBatch28
  | 29 => exact checkedBatch29
  | 30 => exact checkedBatch30
  | 31 => exact checkedBatch31
  | 32 => exact checkedBatch32
  | 33 => exact checkedBatch33
  | 34 => exact checkedBatch34
  | 35 => exact checkedBatch35
  | 36 => exact checkedBatch36
  | 37 => exact checkedBatch37
  | 38 => exact checkedBatch38
  | 39 => exact checkedBatch39
  | 40 => exact checkedBatch40
  | 41 => exact checkedBatch41
  | i + 42 => omega

theorem rankThrough72_correct {x : ℕ} (hx : 1 ≤ x) (hcap : Nat.log 2 x ≤ 72) :
    rankThrough72 x = (rank x : ℤ) := by
  rw [rank_eq_moebius hx hcap, rankThrough72]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [floorRoot_eq_nthRoot (by have := (Finset.mem_Icc.mp hk).1; omega)]

theorem rootsThrough72_correct {x : ℕ} (hx : 2 ≤ x) (hcap : Nat.log 2 x ≤ 72) :
    rootsThrough72 x = rootSum x := by
  rw [rootSum_eq_exponents hx hcap, rootsThrough72]
  apply Finset.sum_congr rfl
  intro k hk
  rw [floorRoot_eq_nthRoot (by have := (Finset.mem_Icc.mp hk).1; omega)]

theorem finite_fixed_points {e b : ℕ} (he : 4 ≤ e) (hb : 2 ≤ b)
    (hcut : b ^ e ≤ 2 ^ cutoff e) :
    rank (b ^ e) = rootSum (b ^ e) ↔ b ^ e = 81 := by
  have hx : 2 ≤ b ^ e :=
    Nat.le_trans hb (by
      simpa only [Nat.pow_one] using
        Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ e))
  have hbig : b ^ e < 2 ^ 73 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hcut (Nat.pow_le_pow_right (by decide) (cutoff_le e)))
      (by decide)
  have hcap : Nat.log 2 (b ^ e) ≤ 72 := by
    have hh := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : b ^ e ≠ 0)).2 hbig
    omega
  have h := finite_classification_certified batch_checked he hb hcut
  rw [rankThrough72_correct (by omega) hcap, rootsThrough72_correct hx hcap] at h
  exact_mod_cast h

end FrontierMath.OeisA395562
