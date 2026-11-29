import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for the two Lucas-odd suffixes, using finite paired sums. -/
namespace FrontierMath.OeisA399306

def lucasTerm : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucasTerm (n + 1) + lucasTerm n

/-- The Fibonacci weights starting with F(-1)=1, F(0)=0. -/
def shiftedFibTerm : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => shiftedFibTerm (n + 1) + shiftedFibTerm n

private def digitSumFrom (weight : Nat → Nat) (i : Nat) : List Bool → Nat
  | [] => 0
  | d :: ds => (if d then weight i else 0) + digitSumFrom weight (i+1) ds

/-- The value represented by a list of Lucas digits in units-first order. -/
def lucasValue (ds : List Bool) : Nat := digitSumFrom lucasTerm 0 ds

/-- The corresponding shifted Fibonacci sum. -/
def fibonacciValue (ds : List Bool) : Nat := digitSumFrom shiftedFibTerm 0 ds

private theorem digitSumFrom_append_zeros (weight : Nat → Nat) (i : Nat)
    (ds : List Bool) (k : Nat) :
    digitSumFrom weight i (ds ++ List.replicate k false) = digitSumFrom weight i ds := by
  induction ds generalizing i with
  | nil =>
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      have h := ih (i+1)
      simpa [List.replicate_succ, digitSumFrom] using h
  | cons d ds ih =>
    simp [digitSumFrom, ih]

theorem lucasValue_append_zeros (ds : List Bool) (k : Nat) :
    lucasValue (ds ++ List.replicate k false) = lucasValue ds :=
  digitSumFrom_append_zeros lucasTerm 0 ds k

private theorem digitSumFrom_append_digit (weight : Nat → Nat) (i : Nat)
    (ds : List Bool) (b : Bool) :
    digitSumFrom weight i (ds ++ [b]) =
      digitSumFrom weight i ds + (if b then weight (i + ds.length) else 0) := by
  induction ds generalizing i with
  | nil => simp [digitSumFrom]
  | cons d ds ih =>
    simp only [List.cons_append, digitSumFrom, List.length_cons, ih]
    simp [Nat.add_left_comm, Nat.add_comm]

theorem lucasValue_append_digit (ds : List Bool) (b : Bool) :
    lucasValue (ds ++ [b]) = lucasValue ds + if b then lucasTerm ds.length else 0 := by
  simpa [lucasValue] using digitSumFrom_append_digit lucasTerm 0 ds b

/-- Suffix 1, with digits 1 and 2 ruled out, or suffix 1010,
    with digit 4 ruled out. Missing high digits may be padded with zeros. -/
def OddSuffix (ds : List Bool) : Prop :=
  ∃ tail, ds = true :: false :: false :: tail ∨
    ds = false :: true :: false :: true :: false :: tail

private theorem padded_getElem? (ds : List Bool) (k i : Nat) (h : i < ds.length+k) :
    (ds ++ List.replicate k false)[i]? = some (ds[i]?.getD false) := by
  by_cases inside : i < ds.length
  · rw [List.getElem?_append_left inside, List.getElem?_eq_getElem inside]
    rfl
  · have past : ds.length ≤ i := by omega
    rw [List.getElem?_append_right past, List.getElem?_replicate, if_pos (by omega),
      List.getElem?_eq_none_iff.mpr past]
    rfl

/-- Default-zero indexing recognizes the first Lucas-odd suffix even
    when the representation has fewer than three explicitly stored digits. -/
theorem first_padded_shape (ds : List Bool)
    (zero : ds[0]?.getD false = true) (one : ds[1]?.getD false = false)
    (two : ds[2]?.getD false = false) :
    ∃ tail, ds ++ List.replicate 3 false = true :: false :: false :: tail := by
  let padded := ds ++ List.replicate 3 false
  have prefixEq : padded.take 3 = [true, false, false] := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    by_cases small : i < 3
    · rw [if_pos small, padded_getElem? ds 3 i (by omega)]
      have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases with rfl | rfl | rfl <;> simp [zero, one, two]
    · rw [if_neg small]
      exact (List.getElem?_eq_none_iff.mpr (by simpa using Nat.le_of_not_gt small)).symm
  have whole := (List.take_append_drop 3 padded).symm
  rw [prefixEq] at whole
  exact ⟨padded.drop 3, whole⟩

/-- Default-zero indexing recognizes the second Lucas-odd suffix, allowing
    digit four to be absent when the representation has length four. -/
theorem second_padded_shape (ds : List Bool)
    (zero : ds[0]?.getD false = false) (one : ds[1]?.getD false = true)
    (two : ds[2]?.getD false = false) (three : ds[3]?.getD false = true)
    (four : ds[4]?.getD false = false) :
    ∃ tail, ds ++ List.replicate 5 false = false :: true :: false :: true :: false :: tail := by
  let padded := ds ++ List.replicate 5 false
  have prefixEq : padded.take 5 = [false, true, false, true, false] := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    by_cases small : i < 5
    · rw [if_pos small, padded_getElem? ds 5 i (by omega)]
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl <;> simp [zero, one, two, three, four]
    · rw [if_neg small]
      exact (List.getElem?_eq_none_iff.mpr (by simpa using Nat.le_of_not_gt small)).symm
  have whole := (List.take_append_drop 5 padded).symm
  rw [prefixEq] at whole
  exact ⟨padded.drop 5, whole⟩

section ordered

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def bit (d : Bool) : K := if d then 1 else 0

def errorEval (t : K) : List Bool → K
  | [] => 0
  | d :: ds => bit d - t * errorEval t ds

private theorem lucas_fib_identity {t α : K} (hquad : t^2+t=1) (hinv : (1+2*t)*α=1)
    (i : Nat) :
    (shiftedFibTerm i : K) = (t*α) * (lucasTerm i : K) + α * (-t)^i := by
  let S (i : Nat) := (shiftedFibTerm i : K) = (t*α) * (lucasTerm i : K) + α * (-t)^i
  have pairs : ∀ i, S i ∧ S (i+1) := by
    intro i
    induction i with
    | zero =>
      constructor
      · norm_num [S, shiftedFibTerm, lucasTerm]; linarith
      · norm_num [S, shiftedFibTerm, lucasTerm]; ring
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      change
        ((shiftedFibTerm (i+1) + shiftedFibTerm i : Nat) : K) =
          (t*α) * ((lucasTerm (i+1) + lucasTerm i : Nat) : K) + α * (-t)^(i+2)
      have powEq : (-t)^(i+2) = (-t)^(i+1) + (-t)^i := by
        have tEq : (-t)^2 = (-t)+1 := by nlinarith
        calc
          _ = (-t)^i * (-t)^2 := pow_add _ _ _
          _ = (-t)^i * ((-t)+1) := by rw [tEq]
          _ = _ := by rw [pow_succ]; ring
      rw [Nat.cast_add, Nat.cast_add, powEq, show (shiftedFibTerm (i+1) : K) = _ from ih.2,
        show (shiftedFibTerm i : K) = _ from ih.1]
      ring
  exact (pairs i).1

private theorem sum_identity {t α : K} (hquad : t^2+t=1) (hinv : (1+2*t)*α=1)
    (ds : List Bool) (i : Nat) :
    (digitSumFrom shiftedFibTerm i ds : K) =
      (t*α) * (digitSumFrom lucasTerm i ds : K) + α * (-t)^i * errorEval t ds := by
  induction ds generalizing i with
  | nil => simp [digitSumFrom, errorEval]
  | cons d ds ih =>
    cases d
    · simp only [digitSumFrom, errorEval, bit, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [ih, pow_succ]
      ring
    · simp only [digitSumFrom, errorEval, bit, ↓reduceIte, Nat.cast_add]
      rw [ih, lucas_fib_identity hquad hinv, pow_succ]
      ring

/-- The Lucas and shifted Fibonacci valuations differ by the negative-base error. -/
theorem lucas_error_identity {t α : K} (hquad : t^2+t=1) (hinv : (1+2*t)*α=1)
    (ds : List Bool) :
    (fibonacciValue ds : K) = (t*α) * (lucasValue ds : K) + α * errorEval t ds := by
  simpa [fibonacciValue, lucasValue] using sum_identity hquad hinv ds 0

theorem eval_bounds {t : K} (ht : 0 < t) (ht1 : t < 1) (hquad : t^2+t=1) :
    ∀ ds, -1 < errorEval t ds ∧ errorEval t ds < 1+t
  | [] => by
    change (-1 : K) < 0 ∧ (0 : K) < 1+t
    constructor <;> linarith
  | [a] => by
    cases a <;> simp [errorEval, bit] <;> linarith
  | a :: b :: ds => by
    obtain ⟨lower, upper⟩ := eval_bounds ht ht1 hquad ds
    have scalePos : 0 < t^2 := pow_pos ht 2
    have lo := mul_lt_mul_of_pos_left lower scalePos
    have hi := mul_lt_mul_of_pos_left upper scalePos
    have scaletop : t^2 * (1+t) = t := by
      calc
        _ = t * (t^2+t) := by ring
        _ = _ := by rw [hquad, mul_one]
    rw [scaletop] at hi
    have al : (0 : K) ≤ bit a := by cases a <;> simp [bit]
    have au : bit a ≤ (1 : K) := by cases a <;> simp [bit]
    have bl : (0 : K) ≤ bit b := by cases b <;> simp [bit]
    have bu : bit b ≤ (1 : K) := by cases b <;> simp [bit]
    have tmlo := mul_le_mul_of_nonneg_left bl ht.le
    have tmhi := mul_le_mul_of_nonneg_left bu ht.le
    have evalEq : errorEval t (a :: b :: ds) =
        bit a - t * bit b + t^2 * errorEval t ds := by simp only [errorEval]; ring
    rw [evalEq]
    constructor <;> linarith

theorem first_error {t : K} (ht : 0 < t) (ht1 : t < 1) (hquad : t^2+t=1)
    (ds : List Bool) :
    t < errorEval t (true :: false :: false :: ds) ∧
      errorEval t (true :: false :: false :: ds) < 1+t^3 := by
  have h := eval_bounds ht ht1 hquad ds
  have pos : 0 < t^3 := pow_pos ht 3
  have lo := mul_lt_mul_of_pos_left h.1 pos
  have hi := mul_lt_mul_of_pos_left h.2 pos
  have hsc : t^3 * (1+t) = t^2 := by
    calc
      _ = t^2 * (t^2+t) := by ring
      _ = _ := by rw [hquad, mul_one]
  rw [hsc] at hi
  have eq : errorEval t (true :: false :: false :: ds) = 1 - t^3 * errorEval t ds := by
    simp only [errorEval, bit, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [eq]
  constructor <;> linarith

theorem second_error {t : K} (ht : 0 < t) (ht1 : t < 1) (hquad : t^2+t=1)
    (ds : List Bool) :
    -1 < errorEval t (false :: true :: false :: true :: false :: ds) ∧
      errorEval t (false :: true :: false :: true :: false :: ds) < -t-t^3+t^5 := by
  have h := eval_bounds ht ht1 hquad ds
  have pos : 0 < t^5 := pow_pos ht 5
  have lo := mul_lt_mul_of_pos_left h.1 pos
  have hi := mul_lt_mul_of_pos_left h.2 pos
  have hsc : t^5 * (1+t) = t^4 := by
    calc
      _ = t^4 * (t^2+t) := by ring
      _ = _ := by rw [hquad, mul_one]
  rw [hsc] at hi
  have p34 : t^3+t^4 = t^2 := by
    calc
      _ = t^2 * (t^2+t) := by ring
      _ = _ := by rw [hquad, mul_one]
  have eq : errorEval t (false :: true :: false :: true :: false :: ds) =
      -t - t^3 - t^5 * errorEval t ds := by
    simp only [errorEval, bit, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [eq]
  constructor <;> linarith

theorem tCube {t : K} (hquad : t^2+t=1) : t^3 = 2*t-1 := by
  have sq : t^2 = 1-t := by linarith
  calc
    _ = t*t^2 := by ring
    _ = t*(1-t) := by rw [← sq]
    _ = t-t^2 := by ring
    _ = _ := by linarith

theorem tFifth {t : K} (hquad : t^2+t=1) : t^5 = 5*t-3 := by
  have sq : t^2 = 1-t := by linarith
  calc
    _ = t^2*t^3 := by ring
    _ = (1-t)*(2*t-1) := by rw [sq, tCube hquad]
    _ = 3*t-1-2*t^2 := by ring
    _ = _ := by linarith

/-- In either Lucas-odd suffix case the next integer above lambda*(n+1)
    is within 2/5, where lambda = t*alpha, t = (sqrt(5)-1)/2,
    and alpha = 1/sqrt(5). The conclusion avoids division in the carrier. -/
theorem lucas_suffix_gap {t α : K} (ht : 0 < t) (ha : 0 < α)
    (hquad : t^2+t=1) (hinv : (1+2*t)*α=1) (hsmall : 8*t<5)
    {ds : List Bool} (suffix : OddSuffix ds) :
    ∃ y : Nat, 0 < (y : K) - (t*α)*((lucasValue ds : K)+1) ∧
      5*((y : K) - (t*α)*((lucasValue ds : K)+1)) ≤ 2 := by
  have ht1 : t < 1 := by linarith
  have identity := lucas_error_identity hquad hinv
  obtain ⟨tail, rfl | rfl⟩ := suffix
  · let ds := true :: false :: false :: tail
    let E := errorEval t ds
    obtain ⟨lo, hi⟩ : t < E ∧ E < 1+t^3 := first_error ht ht1 hquad tail
    have hi' : E < 2*t := by rw [tCube hquad] at hi; linarith
    have lo' := mul_lt_mul_of_pos_left lo ha
    have hi'' := mul_lt_mul_of_pos_left hi' ha
    have ta : t*α < α := by simpa using mul_lt_mul_of_pos_right ht1 ha
    refine ⟨fibonacciValue ds, ?_⟩
    change 0 < (fibonacciValue ds : K) - (t*α)*((lucasValue ds : K)+1) ∧
      5*((fibonacciValue ds : K) - (t*α)*((lucasValue ds : K)+1)) ≤ 2
    rw [identity]
    change 0 < (t*α) * (lucasValue ds : K) + α * E - (t*α)*((lucasValue ds : K)+1) ∧
      5*((t*α) * (lucasValue ds : K) + α * E - (t*α)*((lucasValue ds : K)+1)) ≤ 2
    constructor <;> linarith
  · let ds := false :: true :: false :: true :: false :: tail
    let E := errorEval t ds
    obtain ⟨lo, hi⟩ : -1 < E ∧ E < -t-t^3+t^5 := second_error ht ht1 hquad tail
    have hi' : E < 2*t-2 := by rw [tCube hquad, tFifth hquad] at hi; linarith
    have lo' := mul_lt_mul_of_pos_left lo ha
    have hi'' := mul_lt_mul_of_pos_left hi' ha
    have atPos : 0 < t*α := mul_pos ht ha
    have tt : 11*t < 7 := by linarith
    have tt' := mul_lt_mul_of_pos_right tt ha
    refine ⟨fibonacciValue ds + 1, ?_⟩
    change 0 < ((fibonacciValue ds + 1 : Nat) : K) - (t*α)*((lucasValue ds : K)+1) ∧
      5*(((fibonacciValue ds + 1 : Nat) : K) - (t*α)*((lucasValue ds : K)+1)) ≤ 2
    rw [Nat.cast_add, Nat.cast_one, identity]
    change 0 < ((t*α) * (lucasValue ds : K) + α * E + 1) - (t*α)*((lucasValue ds : K)+1) ∧
      5*(((t*α) * (lucasValue ds : K) + α * E + 1) - (t*α)*((lucasValue ds : K)+1)) ≤ 2
    constructor <;> linarith

/-- Padding an expansion by zeros preserves the same bound on the original value. -/
theorem lucas_padded_suffix_gap {t α : K} (ht : 0 < t) (ha : 0 < α)
    (hquad : t^2+t=1) (hinv : (1+2*t)*α=1) (hsmall : 8*t<5)
    {ds : List Bool} {k : Nat} (suffix : OddSuffix (ds ++ List.replicate k false)) :
    ∃ y : Nat, 0 < (y : K) - (t*α)*((lucasValue ds : K)+1) ∧
      5*((y : K) - (t*α)*((lucasValue ds : K)+1)) ≤ 2 := by
  simpa [lucasValue_append_zeros] using lucas_suffix_gap ht ha hquad hinv hsmall suffix

end ordered
end FrontierMath.OeisA399306
