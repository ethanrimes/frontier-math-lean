import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace FrontierMath.OeisA395562

private def rootSearch (k x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid ^ k ≤ x then rootSearch k x fuel mid hi
    else rootSearch k x fuel lo mid

private theorem rootSearch_spec (k x fuel lo hi : ℕ)
    (hl : lo ^ k ≤ x) (hh : x < hi ^ k) (hlt : lo < hi)
    (hgap : hi ≤ lo + 2 ^ fuel) :
    let r := rootSearch k x fuel lo hi
    r ^ k ≤ x ∧ x < (r + 1) ^ k := by
  induction fuel generalizing lo hi with
  | zero =>
    have h : hi = lo + 1 := by
      simp only [Nat.pow_zero] at hgap
      omega
    subst hi
    exact ⟨hl, hh⟩
  | succ fuel ih =>
    let mid := (lo + hi) / 2
    have hmidlo : lo ≤ mid := by dsimp [mid]; omega
    have hmidhi : mid < hi := by dsimp [mid]; omega
    simp only [Nat.pow_succ] at hgap
    change let r := if mid ^ k ≤ x then rootSearch k x fuel mid hi
                    else rootSearch k x fuel lo mid
           r ^ k ≤ x ∧ x < (r + 1) ^ k
    split
    · exact ih mid hi (by assumption) hh hmidhi (by dsimp [mid]; omega)
    · have hmb : x < mid ^ k := by omega
      have hlm : lo < mid := by
        by_cases h : lo < mid
        · exact h
        · have h' : mid = lo := by omega
          rw [h'] at hmb
          omega
      exact ih lo mid hl hmb hlm (by dsimp [mid]; omega)

/-- Integer floor root by binary search, bracketed using the binary logarithm. -/
def floorRoot (k x : ℕ) : ℕ :=
  let bits := Nat.log 2 x / k + 1
  rootSearch k x bits 0 (2 ^ bits)

theorem floorRoot_spec {k x : ℕ} (hk : 0 < k) :
    (floorRoot k x) ^ k ≤ x ∧ x < (floorRoot k x + 1) ^ k := by
  unfold floorRoot
  let bits := Nat.log 2 x / k + 1
  have hlo : 0 ^ k ≤ x := by rw [Nat.zero_pow (by omega)]; omega
  have hb : Nat.log 2 x + 1 ≤ bits * k := by
    dsimp [bits]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Nat.log 2 x / k) k]
    have hm := Nat.mod_add_div (Nat.log 2 x) k
    have hml := Nat.mod_lt (Nat.log 2 x) hk
    omega
  have hhi : x < (2 ^ bits) ^ k := by
    rw [← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) x)
      (Nat.pow_le_pow_right (by decide) hb)
  exact rootSearch_spec k x bits 0 (2 ^ bits) hlo hhi (Nat.pow_pos (by decide)) (by simp)

theorem floorRoot_eq_nthRoot {k x : ℕ} (hk : 0 < k) : floorRoot k x = Nat.nthRoot k x := by
  obtain ⟨hlo, hhi⟩ := floorRoot_spec (k := k) (x := x) hk
  exact (Nat.nthRoot_eq_of_le_of_lt hlo hhi).symm

end FrontierMath.OeisA395562
