import Mathlib.Data.Nat.Digits.Defs

namespace FrontierMath.OeisA397524

/-- The sum of the digits of a nonnegative integer in base ten. -/
def decimalDigitSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 10 + decimalDigitSum ((n + 1) / 10)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (by decide)

@[simp] theorem decimalDigitSum_zero : decimalDigitSum 0 = 0 := by rw [decimalDigitSum]

theorem decimalDigitSum_divMod (n : Nat) :
    decimalDigitSum n = n % 10 + decimalDigitSum (n / 10) := by
  cases n with
  | zero => simp
  | succ n => rw [decimalDigitSum]

theorem decimalDigitSum_eq_sum_digits (n : Nat) :
    decimalDigitSum n = (Nat.digits 10 n).sum := by
  refine Nat.strongRecOn n ?_
  intro n ih
  by_cases hz : n = 0
  · simp [hz]
  · have hp := Nat.pos_of_ne_zero hz
    rw [decimalDigitSum_divMod, Nat.digits_def' (by decide : 1 < 10) hp,
      List.sum_cons, ih (n / 10) (Nat.div_lt_self hp (by decide))]

/-- Appending a low block of a specified decimal width adds the two digit sums. -/
theorem decimalDigitSum_append (high low width : Nat) (h : low < 10 ^ width) :
    decimalDigitSum (high * 10 ^ width + low) =
      decimalDigitSum high + decimalDigitSum low := by
  induction width generalizing low with
  | zero =>
    have hlo : low = 0 := by simpa [Nat.lt_succ_iff] using h
    simp [hlo]
  | succ width ih =>
    have hlow : low / 10 < 10 ^ width := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      simpa [Nat.pow_succ] using h
    have harg : high * 10 ^ (width + 1) + low = low + 10 * (high * 10 ^ width) := by
      rw [Nat.pow_succ']
      simp only [Nat.mul_left_comm high 10, Nat.add_comm]
    rw [harg, decimalDigitSum_divMod, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 10),
      Nat.add_comm (low / 10), ih _ hlow]
    rw [decimalDigitSum_divMod low]
    omega

/-- Repeat a block with the given decimal width, including its leading zeroes. -/
def repeatBlock (block width : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => repeatBlock block width count * 10 ^ width + block

@[simp] theorem repeatBlock_zero (block width : Nat) :
    repeatBlock block width 0 = 0 := rfl

theorem repeatBlock_succ (block width count : Nat) :
    repeatBlock block width (count + 1) = repeatBlock block width count * 10 ^ width + block :=
  rfl

theorem decimalDigitSum_repeatBlock (block width count : Nat) (h : block < 10 ^ width) :
    decimalDigitSum (repeatBlock block width count) = count * decimalDigitSum block := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [repeatBlock_succ, decimalDigitSum_append _ _ _ h, ih, Nat.succ_mul]

theorem repeatBlock_lt_pow (block width count : Nat) (h : block < 10 ^ width) :
    repeatBlock block width count < 10 ^ (width * count) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [repeatBlock_succ, Nat.mul_succ, Nat.pow_add]
    calc
      repeatBlock block width count * 10 ^ width + block <
          repeatBlock block width count * 10 ^ width + 10 ^ width :=
        Nat.add_lt_add_left h _
      _ = (repeatBlock block width count + 1) * 10 ^ width := by
        simp only [Nat.add_mul, Nat.one_mul]
      _ ≤ 10 ^ (width * count) * 10 ^ width := Nat.mul_le_mul_right _ ih

/-- The denominator-free form of the geometric series for a repeated block. -/
theorem repeatBlock_scale (block width count : Nat) :
    repeatBlock block width count * (10 ^ width - 1) + block =
      block * 10 ^ (width * count) := by
  have hb : 10 ^ width - 1 + 1 = 10 ^ width :=
    Nat.sub_add_cancel (Nat.pow_pos (by decide))
  induction count with
  | zero => simp
  | succ count ih =>
    rw [repeatBlock_succ, Nat.mul_succ, Nat.pow_add, ← Nat.mul_assoc, ← ih]
    calc
      (repeatBlock block width count * 10 ^ width + block) * (10 ^ width - 1) + block =
          repeatBlock block width count * 10 ^ width * (10 ^ width - 1) +
            block * (10 ^ width - 1 + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      _ = (repeatBlock block width count * (10 ^ width - 1) + block) * 10 ^ width := by
        rw [hb, Nat.add_mul, Nat.mul_right_comm (repeatBlock block width count)]

end FrontierMath.OeisA397524
