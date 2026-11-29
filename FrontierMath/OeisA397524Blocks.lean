import FrontierMath.OeisA397524Digits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FrontierMath.OeisA397524

def basePosition (i j k : Nat) : Nat := 11820*i + 1278*j + 841*k
def ratePosition (i j k : Nat) : Nat := 2088*i + 225*j + 144*k
def position (e : Nat × Nat × Nat × Int) (u : Nat) : Nat :=
  basePosition e.1 e.2.1 e.2.2.1 + ratePosition e.1 e.2.1 e.2.2.1*u

structure Block where
  term : Nat × Nat × Nat × Int
  (high low : Nat)
  (phase copies rate : Nat)
  (repeated tail : Nat)
deriving DecidableEq

def Block.count (b : Block) (u : Nat) : Nat := b.copies + b.rate*u

def Block.width (b : Block) (u : Nat) : Nat := 9*b.count u + b.phase

def Block.value (b : Block) (u : Nat) : Nat :=
  repeatBlock b.repeated 9 (b.count u) * 10^b.phase + b.tail

def Block.valid (b : Block) (q : Nat) (above : Nat × Nat × Nat × Int) : Prop :=
  b.tail < 10^b.phase ∧ b.repeated < 10^9 ∧
  q*b.repeated + b.high = b.high*10^9 ∧
  (q : Int)*b.tail + b.low = (b.high : Int)*10^b.phase + b.term.2.2.2 ∧
  basePosition b.term.1 b.term.2.1 b.term.2.2.1 + 9*b.copies + b.phase =
    basePosition above.1 above.2.1 above.2.2.1 ∧
  ratePosition b.term.1 b.term.2.1 b.term.2.2.1 + 9*b.rate =
    ratePosition above.1 above.2.1 above.2.2.1

instance (b : Block) (q : Nat) (above : Nat × Nat × Nat × Int) :
    Decidable (b.valid q above) := by
  unfold Block.valid
  infer_instance

theorem Block.position_next {b : Block} {q : Nat} {above : Nat × Nat × Nat × Int}
    (h : b.valid q above) (u : Nat) :
    position b.term u + b.width u = position above u := by
  obtain ⟨_, _, _, _, hbase, hrate⟩ := h
  simp only [position, Block.width, Block.count]
  rw [← hbase, ← hrate]
  ring

private theorem repeat_scale {q high repeated : Nat}
    (h : q*repeated + high = high*10^9) (n : Nat) :
    q * repeatBlock repeated 9 n + high = high * 10^(9*n) := by
  induction n with
  | zero => simp [repeatBlock]
  | succ n ih =>
    rw [repeatBlock_succ, Nat.mul_succ, pow_add]
    calc
      q * (repeatBlock repeated 9 n * 10^9 + repeated) + high =
        q * repeatBlock repeated 9 n * 10^9 + (q*repeated + high) := by ring
      _ = (q * repeatBlock repeated 9 n + high)*10^9 := by rw [h]; ring
      _ = _ := by rw [ih]; ring

theorem Block.value_eq {b : Block} {q : Nat} {above : Nat × Nat × Nat × Int}
    (h : b.valid q above) (u : Nat) :
    (q : Int) * b.value u + b.low =
      (b.high : Int) * 10^b.width u + b.term.2.2.2 := by
  obtain ⟨_, _, hr, ht, _, _⟩ := h
  have hs := congrArg (fun x : Nat => (x : Int)) (repeat_scale hr (b.count u))
  push_cast at hs
  simp only [Block.value, Block.width, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_add]
  calc
    (q : Int) * ((repeatBlock b.repeated 9 (b.count u) : Int) * 10^b.phase + b.tail)
        + b.low =
      ((q : Int) * repeatBlock b.repeated 9 (b.count u)) * 10^b.phase +
        ((q : Int)*b.tail + b.low) := by ring
    _ = ((q : Int) * repeatBlock b.repeated 9 (b.count u) + b.high)*10^b.phase +
        b.term.2.2.2 := by rw [ht]; ring
    _ = _ := by rw [hs]; ring

theorem Block.value_lt {b : Block} {q : Nat} {above : Nat × Nat × Nat × Int}
    (h : b.valid q above) (u : Nat) : b.value u < 10^b.width u := by
  have hr := repeatBlock_lt_pow b.repeated 9 (b.count u) h.2.1
  rw [Block.value, Block.width, pow_add]
  calc
    repeatBlock b.repeated 9 (b.count u) * 10^b.phase + b.tail <
      (repeatBlock b.repeated 9 (b.count u) + 1) * 10^b.phase := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left h.1 _
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem Block.digits {b : Block} {q : Nat} {above : Nat × Nat × Nat × Int}
    (h : b.valid q above) (u : Nat) :
    decimalDigitSum (b.value u) =
      b.count u * decimalDigitSum b.repeated + decimalDigitSum b.tail := by
  rw [Block.value, decimalDigitSum_append _ _ _ h.1,
    decimalDigitSum_repeatBlock _ _ _ h.2.1]

def firstTerm (top : Nat × Nat × Nat × Int) : List Block → Nat × Nat × Nat × Int
  | [] => top
  | b :: _ => b.term

def firstCarry (top : Nat) : List Block → Nat
  | [] => top
  | b :: _ => b.low

def validBlocks (q carry : Nat) (top : Nat × Nat × Nat × Int) : List Block → Prop
  | [] => True
  | b :: bs =>
    b.valid q (firstTerm top bs) ∧ b.high = firstCarry carry bs ∧ validBlocks q carry top bs

instance (q carry : Nat) (top : Nat × Nat × Nat × Int) (bs : List Block) :
    Decidable (validBlocks q carry top bs) := by
  induction bs with
  | nil => simp only [validBlocks]; infer_instance
  | cons b bs ih =>
    let _ : Decidable (validBlocks q carry top bs) := ih
    simp only [validBlocks]; infer_instance

def rawValue (high : Int) (u : Nat) : List Block → Int
  | [] => high
  | b :: bs => rawValue high u bs * 10^b.width u + b.term.2.2.2

def quotientValue (top u : Nat) : List Block → Nat
  | [] => top
  | b :: bs => quotientValue top u bs * 10^b.width u + b.value u

theorem raw_eq_quotient {q carry top : Nat} {term : Nat × Nat × Nat × Int}
    {bs : List Block} (h : validBlocks q carry term bs)
    (ht : term.2.2.2 = (q : Int)*top + carry) (u : Nat) :
    rawValue term.2.2.2 u bs = (q : Int)*quotientValue top u bs + firstCarry carry bs := by
  induction bs with
  | nil => simpa [rawValue, quotientValue, firstCarry] using ht
  | cons b bs ih =>
    obtain ⟨hb,hcarry,hs⟩ := h
    simp only [rawValue, quotientValue, firstCarry, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [ih hs, ← hcarry]
    have he := Block.value_eq hb u
    calc
      ((q : Int)*quotientValue top u bs + b.high)*10^b.width u + b.term.2.2.2 =
        ((q : Int)*quotientValue top u bs)*10^b.width u +
          ((b.high : Int)*10^b.width u+b.term.2.2.2) := by ring
      _ = _ := by rw [← he]; ring

def allTerms (top : Nat × Nat × Nat × Int) (bs : List Block) :
    List (Nat × Nat × Nat × Int) := bs.map Block.term ++ [top]

def atPosition (term : Nat × Nat × Nat × Int) (u : Nat) : Int :=
  term.2.2.2 * 10^position term u

theorem raw_eq_sum {q carry : Nat} {term : Nat × Nat × Nat × Int}
    {bs : List Block} (h : validBlocks q carry term bs) (u : Nat) :
    rawValue term.2.2.2 u bs * 10^position (firstTerm term bs) u =
      ((allTerms term bs).map (fun t => atPosition t u)).sum := by
  induction bs with
  | nil => simp [rawValue, firstTerm, allTerms, atPosition]
  | cons b bs ih =>
    obtain ⟨hb,_,hs⟩ := h
    simp only [rawValue, firstTerm, allTerms, List.map_cons, List.cons_append, List.sum_cons,
      atPosition]
    have hp := Block.position_next hb u
    calc
      (rawValue term.2.2.2 u bs * 10^b.width u + b.term.2.2.2) * 10^position b.term u =
        b.term.2.2.2 * 10^position b.term u +
          rawValue term.2.2.2 u bs * (10^position b.term u*10^b.width u) := by ring
      _ = _ := by rw [← pow_add, hp, ih hs]; rfl

def evalDigits (top u : Nat) : List Block → Nat
  | [] => decimalDigitSum top
  | b :: bs => evalDigits top u bs +
    (b.count u * decimalDigitSum b.repeated + decimalDigitSum b.tail)

def digitGrowth : List Block → Nat
  | [] => 0
  | b :: bs => digitGrowth bs + b.rate * decimalDigitSum b.repeated

theorem quotient_digits {q carry top : Nat} {term : Nat × Nat × Nat × Int}
    {bs : List Block} (h : validBlocks q carry term bs) (u : Nat) :
    decimalDigitSum (quotientValue top u bs) = evalDigits top 0 bs + digitGrowth bs*u := by
  induction bs with
  | nil => simp [quotientValue, evalDigits, digitGrowth]
  | cons b bs ih =>
    obtain ⟨hb,_,hs⟩ := h
    simp only [quotientValue, decimalDigitSum_append _ _ _ (Block.value_lt hb u),
      ih hs, Block.digits hb u, evalDigits, digitGrowth, Block.count]
    ring

theorem first_position_zero {q carry : Nat} {top : Nat × Nat × Nat × Int} {bs : List Block}
    (h : validBlocks q carry top bs)
    (h0 : basePosition (firstTerm top bs).1 (firstTerm top bs).2.1 (firstTerm top bs).2.2.1 = 0 ∧
      ratePosition (firstTerm top bs).1 (firstTerm top bs).2.1 (firstTerm top bs).2.2.1 = 0) (u : Nat) :
    rawValue top.2.2.2 u bs = ((allTerms top bs).map (fun t => atPosition t u)).sum := by
  have hz : position (firstTerm top bs) u = 0 := by simp [position, h0.1, h0.2]
  simpa [hz] using raw_eq_sum h u

end FrontierMath.OeisA397524
