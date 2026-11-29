import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace FrontierMath.OeisA400474

/-- Ordered distinct positive pairs whose sum is at most the threshold. -/
def unrestrictedLoss (a : Nat) : Int :=
  2 * ((a/2 : Nat) : Int)^2 - if a%2 = 0 then 2 * ((a/2 : Nat) : Int) else 0

private def diagonalException (n a : Nat) : Int :=
  if n%3 = 0 ∧ 2*(n/3) ≤ a then 2 else 0

/-- Number excluded by one angle floor, for thresholds strictly below n. -/
def loss (n a : Nat) : Int :=
  unrestrictedLoss a - 2*((a-n/2 : Nat) : Int) + diagonalException n a

private theorem unrestrictedStep (a : Nat) :
    unrestrictedLoss (a+1) - unrestrictedLoss a = 2*((a/2 : Nat) : Int) := by
  unfold unrestrictedLoss
  by_cases h : a%2 = 0
  · have hdiv : (a+1)/2 = a/2 := by omega
    have hmod : ¬(a+1)%2 = 0 := by omega
    simp only [h, hmod, hdiv, if_true, if_false]
    ring
  · have hdiv : (a+1)/2 = a/2+1 := by omega
    have hmod : (a+1)%2 = 0 := by omega
    simp only [h, hmod, hdiv, if_true, if_false, Nat.cast_add, Nat.cast_one]
    ring

private theorem loss_small {n a : Nat} (hn : 3 ≤ n) (ha : a ≤ n/2) :
    loss n a = unrestrictedLoss a := by
  have hsub : a - n/2 = 0 := by omega
  have hex : ¬(n%3 = 0 ∧ 2*(n/3) ≤ a) := by omega
  simp [loss, diagonalException, hsub, hex]

private theorem exception_monotone (n a : Nat) :
    diagonalException n a ≤ diagonalException n (a+1) := by
  unfold diagonalException
  split <;> split <;> omega

private theorem loss_step_lower (n a : Nat) :
    2*((a/2 : Nat) : Int) - 2 ≤ loss n (a+1) - loss n a := by
  have hi := unrestrictedStep a
  have hm := exception_monotone n a
  have hh : a+1-n/2 ≤ (a-n/2)+1 := by omega
  unfold loss
  omega

private def baseFloor (n : Nat) := (n-2)/3
private def remainder (n : Nat) := (n-2)%3
private def slope (n : Nat) : Int := 2*((baseFloor n/2 : Nat) : Int)

private theorem floor_gap {n : Nat} (hn : 6 ≤ n) : baseFloor n + 2 ≤ n/2 := by
  unfold baseFloor
  omega

private theorem step_above {n a : Nat} (hn : 6 ≤ n) (ha : baseFloor n ≤ a) :
    slope n ≤ loss n (a+1) - loss n a := by
  by_cases h : a+1 ≤ n/2
  · rw [loss_small (by omega) h, loss_small (by omega) (by omega), unrestrictedStep]
    unfold slope
    omega
  · have hg := floor_gap hn
    have lower := loss_step_lower n a
    unfold slope
    omega

private theorem step_below {n a : Nat} (hn : 6 ≤ n) (ha : a < baseFloor n) :
    loss n (a+1) - loss n a ≤ slope n := by
  have hg := floor_gap hn
  rw [loss_small (by omega) (by omega), loss_small (by omega) (by omega), unrestrictedStep]
  unfold slope
  omega

private theorem accumulate (f : Nat → Int) (g : Int) (a d : Nat)
    (h : ∀ i < d, g ≤ f (a+i+1) - f (a+i)) :
    g * d ≤ f (a+d) - f a := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₀ := ih (fun i hi => h i (by omega))
    have h₁ := h d (by omega)
    rw [Nat.cast_succ, mul_add, mul_one]
    simp only [Nat.add_assoc] at h₁
    omega

/-- The supporting line through the balanced floor gives a global lower bound. -/
theorem loss_support {n : Nat} (hn : 6 ≤ n) (a : Nat) :
    loss n (baseFloor n) + slope n*((a : Int) - baseFloor n) ≤ loss n a := by
  let q := baseFloor n
  change loss n q + slope n*((a : Int) - q) ≤ loss n a
  by_cases hq : q ≤ a
  · have h := accumulate (loss n) (slope n) q (a-q) fun i _ =>
      step_above hn (by change q ≤ q+i; omega)
    rwa [show q+(a-q)=a by omega, Nat.cast_sub hq, le_sub_iff_add_le, add_comm] at h
  · have hh : a ≤ q := by omega
    have h := accumulate (fun i => -loss n i) (-slope n) a (q-a) fun i hi => by
      have h' := step_below (a := a+i) hn (by change a+i<q; omega)
      omega
    rw [show a+(q-a)=q by omega, Nat.cast_sub hh] at h
    rw [neg_mul, mul_sub] at h
    rw [mul_sub]
    omega

private def balancedLoss (n : Nat) : Int :=
  3*loss n (baseFloor n) + slope n * remainder n

private theorem loss_minimum {n : Nat} (hn : 6 ≤ n) {a b c : Nat}
    (hs : n-2 ≤ a+b+c) :
    balancedLoss n ≤ loss n a + loss n b + loss n c := by
  have hs' : (remainder n : Int) ≤ (a : Int)+b+c-3*baseFloor n := by
    unfold remainder baseFloor
    omega
  have hnonneg : 0 ≤ slope n := by unfold slope; positivity
  calc
    balancedLoss n ≤ 3*loss n (baseFloor n) +
        slope n*((a : Int)+b+c-3*baseFloor n) := by
      unfold balancedLoss
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hs' hnonneg)
    _ = (loss n (baseFloor n)+slope n*((a : Int)-baseFloor n)) +
        (loss n (baseFloor n)+slope n*((b : Int)-baseFloor n)) +
        (loss n (baseFloor n)+slope n*((c : Int)-baseFloor n)) := by ring
    _ ≤ _ := add_le_add (add_le_add (loss_support hn a) (loss_support hn b))
      (loss_support hn c)

def floorAdmissible (n a b c : Nat) : Prop :=
  a < n ∧ b < n ∧ c < n ∧ n-2 ≤ a+b+c ∧ a+b+c ≤ n

instance (n a b c : Nat) : Decidable (floorAdmissible n a b c) := by
  unfold floorAdmissible
  infer_instance

private def balancedFirst (n : Nat) : Nat := baseFloor n + if 1 ≤ remainder n then 1 else 0
private def balancedSecond (n : Nat) : Nat := baseFloor n + if 2 ≤ remainder n then 1 else 0

private theorem balanced_admissible {n : Nat} (hn : 3 ≤ n) :
    floorAdmissible n (balancedFirst n) (balancedSecond n) (baseFloor n) := by
  unfold floorAdmissible balancedFirst balancedSecond baseFloor remainder
  split <;> split <;> omega

private theorem balanced_attains {n : Nat} (hn : 6 ≤ n) :
    loss n (balancedFirst n) + loss n (balancedSecond n) + loss n (baseFloor n) =
      balancedLoss n := by
  have hgap := floor_gap hn
  have hstep : loss n (baseFloor n+1) = loss n (baseFloor n) + slope n := by
    have hs := unrestrictedStep (baseFloor n)
    unfold slope
    rw [loss_small (by omega) (by omega), loss_small (by omega) (by omega)]
    omega
  unfold balancedFirst balancedSecond balancedLoss
  have hr : remainder n < 3 := by unfold remainder; omega
  interval_cases h : remainder n <;> simp [hstep] <;> ring

/-- Number of ordered triples of distinct positive integers summing to n, for n ≥ 3. -/
def totalTriples (n : Nat) : Int :=
  (if n%2 = 0 then ((n-1 : Nat) : Int) * ((n-2)/2 : Nat)
   else (((n-1)/2 : Nat) : Int) * (n-2 : Nat)) -
   3*((n-1)/2 : Nat) + if n%3 = 0 then 2 else 0

/-- The count after excluding the three disjoint forbidden sets. -/
def score (n a b c : Nat) : Int :=
  totalTriples n - (loss n a + loss n b + loss n c)

def correction (n : Nat) : Int :=
  match n%6 with
  | 0 => 6
  | 1 => -3
  | 2 => 4
  | 3 => 3
  | 4 => 0
  | _ => -5

def numerator (n : Nat) : Int := (n : Int)^2-4*n+correction n


private theorem formula_identity {n : Nat} (hn : 6 ≤ n) :
    3*(totalTriples n-balancedLoss n) = numerator n := by
  have hg := floor_gap hn
  unfold balancedLoss
  rw [loss_small (by omega) (by omega)]
  unfold unrestrictedLoss slope baseFloor remainder totalTriples numerator correction
  let z := n/6-1
  have hz : n = 6*z+6+n%6 := by dsimp [z]; omega
  have hmod : n%6 < 6 := by omega
  interval_cases h : n%6
  · have h1 : n = 6*z+6 := by omega
    have h2 : n%2 = 0 := by omega
    have h3 : n%3 = 0 := by omega
    have h4 : ((n-2)/3)/2 = z := by omega
    have h5 : ((n-2)/3)%2 = 1 := by omega
    have h6 : (n-2)%3 = 1 := by omega
    have h7 : (n-1)/2 = 3*z+2 := by omega
    have h8 : n-1 = 6*z+5 := by omega
    have h9 : (n-2)/2 = 3*z+2 := by omega
    rw [h2,h3,h4,h5,h6,h7,h8,h9,h1]
    push_cast
    norm_num
    ring
  · have h1 : n = 6*z+7 := by omega
    have h2 : n%2 = 1 := by omega
    have h3 : n%3 = 1 := by omega
    have h4 : ((n-2)/3)/2 = z := by omega
    have h5 : ((n-2)/3)%2 = 1 := by omega
    have h6 : (n-2)%3 = 2 := by omega
    have h7 : (n-1)/2 = 3*z+3 := by omega
    have h8 : n-2 = 6*z+5 := by omega
    rw [h2,h3,h4,h5,h6,h7,h8,h1]
    push_cast
    norm_num
    ring
  · have h1 : n = 6*z+8 := by omega
    have h2 : n%2 = 0 := by omega
    have h3 : n%3 = 2 := by omega
    have h4 : ((n-2)/3)/2 = z+1 := by omega
    have h5 : ((n-2)/3)%2 = 0 := by omega
    have h6 : (n-2)%3 = 0 := by omega
    have h7 : (n-1)/2 = 3*z+3 := by omega
    have h8 : n-1 = 6*z+7 := by omega
    have h9 : (n-2)/2 = 3*z+3 := by omega
    rw [h2,h3,h4,h5,h6,h7,h8,h9,h1]
    push_cast
    norm_num
    ring
  · have h1 : n = 6*z+9 := by omega
    have h2 : n%2 = 1 := by omega
    have h3 : n%3 = 0 := by omega
    have h4 : ((n-2)/3)/2 = z+1 := by omega
    have h5 : ((n-2)/3)%2 = 0 := by omega
    have h6 : (n-2)%3 = 1 := by omega
    have h7 : (n-1)/2 = 3*z+4 := by omega
    have h8 : n-2 = 6*z+7 := by omega
    rw [h2,h3,h4,h5,h6,h7,h8,h1]
    push_cast
    norm_num
    ring
  · have h1 : n = 6*z+10 := by omega
    have h2 : n%2 = 0 := by omega
    have h3 : n%3 = 1 := by omega
    have h4 : ((n-2)/3)/2 = z+1 := by omega
    have h5 : ((n-2)/3)%2 = 0 := by omega
    have h6 : (n-2)%3 = 2 := by omega
    have h7 : (n-1)/2 = 3*z+4 := by omega
    have h8 : n-1 = 6*z+9 := by omega
    have h9 : (n-2)/2 = 3*z+4 := by omega
    rw [h2,h3,h4,h5,h6,h7,h8,h9,h1]
    push_cast
    norm_num
    ring
  · have h1 : n = 6*z+11 := by omega
    have h2 : n%2 = 1 := by omega
    have h3 : n%3 = 2 := by omega
    have h4 : ((n-2)/3)/2 = z+1 := by omega
    have h5 : ((n-2)/3)%2 = 1 := by omega
    have h6 : (n-2)%3 = 0 := by omega
    have h7 : (n-1)/2 = 3*z+5 := by omega
    have h8 : n-2 = 6*z+9 := by omega
    rw [h2,h3,h4,h5,h6,h7,h8,h1]
    push_cast
    norm_num
    ring

private theorem smallCheck :
    ∀ n a b c : Fin 6, 3 ≤ n.val → floorAdmissible n.val a.val b.val c.val →
      3*score n.val a.val b.val c.val ≤ numerator n.val := by decide +kernel

private theorem smallBalance :
    ∀ n : Fin 6, 3 ≤ n.val →
      3*score n.val (balancedFirst n.val) (balancedSecond n.val) (baseFloor n.val) =
        numerator n.val := by decide +kernel

/-- For admissible floor data, the OEIS quadratic is an upper bound on three
times the exact count. -/
theorem score_upper {n a b c : Nat} (hn : 3 ≤ n) (hf : floorAdmissible n a b c) :
    3*score n a b c ≤ numerator n := by
  by_cases hl : 6 ≤ n
  · have h := loss_minimum hl hf.2.2.2.1
    have hid := formula_identity hl
    unfold score
    omega
  · exact smallCheck ⟨n, by omega⟩ ⟨a, by have := hf.1; omega⟩
      ⟨b, by have := hf.2.1; omega⟩ ⟨c, by have := hf.2.2.1; omega⟩ hn hf

/-- Balanced floors attaining the upper bound, with sum n−2. -/
theorem score_attains {n : Nat} (hn : 3 ≤ n) :
    ∃ a b c : Nat, floorAdmissible n a b c ∧ a+b+c=n-2 ∧
      3*score n a b c = numerator n := by
  refine ⟨balancedFirst n, balancedSecond n, baseFloor n, balanced_admissible hn, ?_, ?_⟩
  · unfold balancedFirst balancedSecond baseFloor remainder
    split <;> split <;> omega
  by_cases hl : 6 ≤ n
  · rw [score, balanced_attains hl]
    exact formula_identity hl
  · exact smallBalance ⟨n, by omega⟩ hn

/-- The exact arithmetic maximum in the angle-floor reduction for A400474. -/
theorem maximum_score {n : Nat} (hn : 3 ≤ n) :
    (∀ a b c, floorAdmissible n a b c → score n a b c ≤ numerator n / 3) ∧
    ∃ a b c, floorAdmissible n a b c ∧ a+b+c=n-2 ∧ score n a b c = numerator n / 3 := by
  constructor
  · intro a b c hf
    have := score_upper hn hf
    omega
  · obtain ⟨a,b,c,hf,hs,he⟩ := score_attains hn
    exact ⟨a,b,c,hf,hs,by omega⟩

end FrontierMath.OeisA400474
