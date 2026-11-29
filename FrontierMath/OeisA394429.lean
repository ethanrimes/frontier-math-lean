import Mathlib.Data.Nat.Log

namespace FrontierMath.OeisA394429

/-- The OEIS map. The power of ten singles out the leading digit. -/
def digitMap (n : ℕ) : ℕ :=
  let p := 10 ^ Nat.log 10 n
  let a := n / p
  a * (n - a * p) + n / 10 * (n % 10)

private def modulus : ℕ := 36049771070

/-- Binary modular exponentiation, with all intermediates bounded. -/
private def powResidue (e : ℕ) : ℕ :=
  if e = 0 then 1
  else
    let r := powResidue (e / 2)
    (r * r * (10 ^ (e % 2))) % modulus
termination_by e
decreasing_by omega

private theorem powResidue_correct (e : ℕ) : powResidue e = 10 ^ e % modulus := by
  rw [powResidue]
  split
  · rename_i h
    subst e
    decide
  · rename_i h
    dsimp only
    rw [powResidue_correct (e / 2)]
    have hh : 10 ^ e = (10 : ℕ) ^ (e / 2) * 10 ^ (e / 2) * 10 ^ (e % 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    rw [hh, Nat.mul_mod (10 ^ (e / 2) * 10 ^ (e / 2)) (10 ^ (e % 2)),
      Nat.mul_mod (10 ^ (e / 2)) (10 ^ (e / 2))]
    rw [← Nat.mul_mod]
termination_by e
decreasing_by omega

private def exponent : ℕ := 285145
private def period : ℕ := 1802488553
private def power (k : ℕ) : ℕ := 10 ^ (exponent + k * period)
private def divisor : ℕ := 3604977107

private theorem power_mod (k : ℕ) : power k % modulus = 11531142810 := by
  induction k with
  | zero =>
    unfold power
    rw [Nat.zero_mul, Nat.add_zero, ← powResidue_correct]
    decide +kernel
  | succ k ih =>
    have step : 10 ^ period % modulus = 25234839750 := by
      rw [← powResidue_correct]
      decide +kernel
    rw [power, Nat.succ_mul, ← Nat.add_assoc, Nat.pow_add, Nat.mul_mod, ← power, ih, step]
    decide +kernel

private theorem power_lb (k : ℕ) : modulus ≤ power k := by
  calc
    modulus ≤ 10 ^ 11 := by decide
    _ ≤ power k := by
      unfold power
      apply Nat.pow_le_pow_right (by decide)
      unfold exponent
      omega

private theorem step_of_digits {d t x y a b : ℕ} (ht : t = 10 ^ d)
    (hal : 1 ≤ a) (hah : a < 10)
    (hlo : a * t ≤ x) (hhi : x < (a + 1) * t) (hb : x % 10 = b)
    (haff : (10 * a + b) * x = 10 * y + 10 * a * a * t + b * b) :
    digitMap x = y := by
  have htlo : t ≤ x := by
    exact Nat.le_trans (by simpa using Nat.mul_le_mul_right t hal) hlo
  have hthi : x < 10 * t :=
    Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul_right t (by omega))
  have hlog : Nat.log 10 x = d := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · simpa only [← ht] using htlo
    · simpa only [Nat.pow_succ, ← ht, Nat.mul_comm] using hthi
  have ha := Nat.div_eq_of_lt_le hlo hhi
  have hsplit := Nat.mod_add_div x 10
  rw [hb] at hsplit
  have hsub : x - a * t + a * t = x := Nat.sub_add_cancel hlo
  have hsub' := congrArg (fun z => (10 * a) * z) hsub
  have hspl' := congrArg (fun z => z * b) hsplit
  simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] at hsub' hspl' haff
  rw [Nat.mul_comm x b] at hspl'
  simp only [digitMap, hlog, ← ht, ha, hb]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 10)
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  omega

private def cycle (q : ℕ) : List ℕ :=
  [70360237300 * q + 22505938889,
   97634679800 * q + 31230141071,
   60833743300 * q + 19458725009,
   79534341200 * q + 25440434699,
   86450505200 * q + 27652689379,
   106507380800 * q + 34068227951,
   79466415400 * q + 25418707457]

private theorem cycle_distinct (q : ℕ) : (cycle q).Nodup := by
  simp only [cycle, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true]
  repeat' apply And.intro
  all_goals first | omega | decide

/-- Every point in the list maps to the one immediately after it. -/
def Follows (f : ℕ → ℕ) : List ℕ → Prop
  | [] | [_] => True
  | x :: y :: xs => f x = y ∧ Follows f (y :: xs)

private theorem cycle_edges (d t q : ℕ) (ht : t = 10 ^ d) (hq : 1 ≤ q)
    (hform : t = 36049771070 * q + 11531142810) :
    Follows digitMap (cycle q ++ (cycle q).take 1) := by
  simp only [cycle, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
    Follows, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply step_of_digits ht (a := 1) (b := 9) <;> omega
  · apply step_of_digits ht (a := 2) (b := 1) <;> omega
  · apply step_of_digits ht (a := 1) (b := 9) <;> omega
  · apply step_of_digits ht (a := 2) (b := 9) <;> omega
  · apply step_of_digits ht (a := 2) (b := 9) <;> omega
  · apply step_of_digits ht (a := 2) (b := 1) <;> omega
  · apply step_of_digits ht (a := 2) (b := 7) <;> omega

private theorem cycle_log (d t q : ℕ) (ht : t = 10 ^ d)
    (hform : t = 36049771070 * q + 11531142810) :
    ∀ x ∈ cycle q, Nat.log 10 x = d := by
  intro x hx
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← ht]
    simp only [cycle, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [Nat.pow_succ, ← ht]
    simp only [cycle, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Every exponent in the stated progression gives seven distinct consecutive points
of a cycle of the OEIS digit map, all having exactly that exponent plus one digits. -/
theorem seven_cycle_family (k : ℕ) :
    ∃ xs : List ℕ, xs.length = 7 ∧ xs.Nodup ∧
      Follows digitMap (xs ++ xs.take 1) ∧
      (∀ x ∈ xs, Nat.log 10 x = 285145 + k * 1802488553) := by
  let t := power k
  let q := t / modulus
  have hq : 1 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < modulus)).2
    simpa only [Nat.one_mul] using power_lb k
  have ht : t = 10 ^ (exponent + k * period) := rfl
  have hform := Nat.mod_add_div t modulus
  change power k % modulus + modulus * q = t at hform
  rw [power_mod] at hform
  have hform' : t = 36049771070 * q + 11531142810 := by
    unfold modulus at hform
    omega
  exact ⟨cycle q, rfl, cycle_distinct q, cycle_edges _ _ _ ht hq hform', cycle_log _ _ _ ht hform'⟩

/-- A394429's digit map has a cycle of exact period seven. -/
theorem exists_seven_cycle :
    ∃ xs : List ℕ, xs.length = 7 ∧ xs.Nodup ∧
      Follows digitMap (xs ++ xs.take 1) :=
  let ⟨xs, hlen, hnodup, hfollows, _⟩ := seven_cycle_family 0
  ⟨xs, hlen, hnodup, hfollows⟩

end FrontierMath.OeisA394429
