import FrontierMath.OeisA094350Suffix
import Mathlib.Data.List.Chain

/-! Brown's minimal Lucas expansions and the Lucas-odd deletion rule. -/
namespace FrontierMath.OeisA399306

open FrontierMath.OeisA094350

private def separated (a b : Bool) : Prop := a = false ∨ b = false

/-- L(0) and L(2) do not appear together. -/
def LowRule (ds : List Bool) : Prop :=
  ds[0]?.getD false = true → ds[2]?.getD false = false

/-- The two restrictions in the minimal Lucas expansion. -/
def ValidLucas (ds : List Bool) : Prop := ds.IsChain separated ∧ LowRule ds

theorem valid_no_adjacent {ds : List Bool} (h : ValidLucas ds) : NoAdjacent ds := by
  intro u v eq
  have hc := (List.isChain_iff_forall_rel_of_append_cons_cons.mp h.1) eq
  simp [separated] at hc

/-- Validity with the usual convention of omitting high zeros. -/
def MinimalLucas (ds : List Bool) : Prop :=
  ValidLucas ds ∧ (ds = [] ∨ ds.getLast? = some true)

/-- The literal criterion in A399306, with the units digit at the head. -/
def LucasOdd (ds : List Bool) : Prop :=
  ¬ ∃ tail, ds = false :: tail ∧ MinimalLucas tail

/-- The units-first spelling of a word ending in 1 or 1010. -/
def EndsLucasOdd (ds : List Bool) : Prop :=
  (∃ tail, ds = true :: tail) ∨ ∃ tail, ds = false :: true :: false :: true :: tail

private theorem beginning_of_bad_low {ds : List Bool}
    (chain : ds.IsChain separated) (bad : ¬ LowRule ds) :
    ∃ tail, ds = true :: false :: true :: tail := by
  have h : ds[0]?.getD false = true ∧ ds[2]?.getD false = true := by
    unfold LowRule at bad
    cases h₂ : ds[2]?.getD false <;> simp_all
  match ds with
  | [] => simp at h
  | [a] => simp at h
  | [a,b] => simp at h
  | a :: b :: c :: tail =>
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    have b0 : b = false := by
      have := (List.isChain_cons_cons.mp chain).1
      simpa [separated] using this
    exact ⟨tail, by rw [b0]⟩

/-- Deleting a trailing zero of a positive minimal Lucas representation
    fails exactly at the suffix 1010. A trailing one is Lucas-odd directly. -/
theorem lucas_odd_iff_ending {ds : List Bool} (nonempty : ds ≠ [])
    (minimal : MinimalLucas ds) : LucasOdd ds ↔ EndsLucasOdd ds := by
  cases ds with
  | nil => exact False.elim (nonempty rfl)
  | cons b ds =>
    cases b
    · have lead : ds.getLast? = some true := by
        have h := minimal.2.resolve_left (by simp)
        cases ds with
        | nil => simp at h
        | cons a ds => simpa [List.getLast?_cons] using h
      have htail := minimal.1.1.tail
      constructor
      · intro odd
        have bad : ¬ LowRule ds := fun low =>
          odd ⟨ds, rfl, ⟨⟨htail, low⟩, Or.inr lead⟩⟩
        obtain ⟨tail, rfl⟩ := beginning_of_bad_low htail bad
        exact Or.inr ⟨tail, rfl⟩
      · rintro (⟨_, h⟩ | ⟨tail, h⟩)
        · simp at h
        · have he : ds = true :: false :: true :: tail := List.cons.inj h |>.2
          subst ds
          rintro ⟨_, eq, ⟨⟨_, low⟩, _⟩⟩
          cases eq
          simp [LowRule] at low
    · constructor
      · exact fun _ => Or.inl ⟨ds, rfl⟩
      · rintro _ ⟨_, h, _⟩
        simp at h

private theorem valid_snoc_false (ds : List Bool) :
    ValidLucas (ds ++ [false]) ↔ ValidLucas ds := by
  have zeroBit (i : Nat) : (ds ++ [false])[i]?.getD false = ds[i]?.getD false := by
    by_cases inside : i < ds.length
    · rw [List.getElem?_append_left inside]
    · have past : ds.length ≤ i := by omega
      rw [List.getElem?_append_right past, List.getElem?_eq_none_iff.mpr past]
      cases i - ds.length <;> simp
  unfold ValidLucas LowRule
  rw [zeroBit 0, zeroBit 2]
  constructor
  · exact fun h => ⟨h.1.left_of_append, h.2⟩
  · intro h
    refine ⟨h.1.append (List.IsChain.singleton _) ?_, h.2⟩
    intro a ha b hb
    simp at hb
    simp [separated, hb]

private theorem valid_snoc_false_true {ds : List Bool} (len : 2 ≤ ds.length) :
    ValidLucas (ds ++ [false,true]) ↔ ValidLucas ds := by
  have bit0 : (ds ++ [false,true])[0]?.getD false = ds[0]?.getD false := by
    rw [List.getElem?_append_left (by omega)]
  have bit2 : (ds ++ [false,true])[2]?.getD false = ds[2]?.getD false := by
    by_cases inside : 2 < ds.length
    · rw [List.getElem?_append_left inside]
    · have eq : ds.length = 2 := by omega
      rw [List.getElem?_append_right (by omega : ds.length ≤ 2),
        List.getElem?_eq_none_iff.mpr (by omega : ds.length ≤ 2)]
      simp [eq]
  unfold ValidLucas LowRule
  rw [bit0, bit2]
  constructor
  · exact fun h => ⟨h.1.left_of_append, h.2⟩
  · intro h
    refine ⟨h.1.append (by simp [List.isChain_cons_cons, separated]) ?_, h.2⟩
    intro a ha b hb
    simp at hb
    simp [separated, hb]

private theorem snoc_exists {ds : List Bool} (nonempty : ds ≠ []) :
    ∃ tail b, ds = tail ++ [b] :=
  List.reverseRecOn ds (fun h => False.elim (h rfl)) (fun tail b _ _ => ⟨tail,b,rfl⟩) nonempty

private theorem last_pair_false {ds : List Bool} {b : Bool}
    (h : (ds ++ [b,true]).IsChain separated) : b = false := by
  have hp := h.right_of_append
  simpa [List.isChain_cons_cons, separated] using hp

private theorem value_snoc_false (ds : List Bool) :
    lucasValue (ds ++ [false]) = lucasValue ds := by
  simp [lucasValue_append_digit]

private theorem value_snoc_pair (ds : List Bool) :
    lucasValue (ds ++ [false,true]) = lucasValue ds + lucasTerm (ds.length+1) := by
  calc
    _ = lucasValue ((ds ++ [false]) ++ [true]) := by rw [List.append_assoc]; rfl
    _ = _ := by
      rw [lucasValue_append_digit (ds ++ [false]) true, lucasValue_append_digit ds false]
      simp

/-- Width k+2, using the largest available Lucas weight first. -/
def greedyWidth : Nat → Nat → List Bool
  | 0, n => if n = 0 then [false,false] else if n = 1 then [false,true] else [true,false]
  | 1, n => if n < 3 then greedyWidth 0 n ++ [false] else [false,false,true]
  | k+2, n =>
    if n < lucasTerm (k+3) then greedyWidth (k+1) n ++ [false]
    else greedyWidth k (n-lucasTerm (k+3)) ++ [false,true]

private def WidthCorrect (k : Nat) : Prop :=
  (∀ n < lucasTerm (k+2), (greedyWidth k n).length = k+2 ∧
      ValidLucas (greedyWidth k n) ∧ lucasValue (greedyWidth k n) = n) ∧
  (∀ ds : List Bool, ds.length = k+2 → ValidLucas ds →
      lucasValue ds < lucasTerm (k+2) ∧ greedyWidth k (lucasValue ds) = ds)


private theorem width_zero : WidthCorrect 0 := by
  constructor
  · intro n hn
    change n < 3 at hn
    have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases cases with rfl | rfl | rfl <;>
      simp [greedyWidth, ValidLucas, LowRule, separated, List.isChain_cons_cons] <;> decide
  · intro ds len valid
    obtain ⟨a, ds, rfl⟩ := List.exists_of_length_succ ds len
    obtain ⟨b, ds, rfl⟩ := List.exists_of_length_succ ds (by simpa using len : ds.length = 1)
    have empty : ds = [] := by
      apply List.eq_nil_iff_length_eq_zero.mpr
      simpa using len
    subst ds
    cases a <;> cases b <;>
      first | decide | (simp [ValidLucas, LowRule, separated, List.isChain_cons_cons] at valid)

private theorem width_one : WidthCorrect 1 := by
  constructor
  · intro n hn
    change n < 4 at hn
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;>
      simp [greedyWidth, ValidLucas, LowRule, separated, List.isChain_cons_cons] <;> decide
  · intro ds len valid
    obtain ⟨a, ds, rfl⟩ := List.exists_of_length_succ ds len
    obtain ⟨b, ds, rfl⟩ := List.exists_of_length_succ ds (by simpa using len : ds.length = 2)
    obtain ⟨c, ds, rfl⟩ := List.exists_of_length_succ ds (by simpa using len : ds.length = 1)
    have empty : ds = [] := by
      apply List.eq_nil_iff_length_eq_zero.mpr
      simpa using len
    subst ds
    cases a <;> cases b <;> cases c <;>
      first | decide | (simp [ValidLucas, LowRule, separated, List.isChain_cons_cons] at valid)

private theorem width_correct (k : Nat) : WidthCorrect k := by
  induction k using Nat.twoStepInduction with
  | zero => exact width_zero
  | one => exact width_one
  | more k earlier previous =>
    have law : lucasTerm (k+4) = lucasTerm (k+3) + lucasTerm (k+2) := rfl
    constructor
    · intro n hn
      change n < lucasTerm (k+4) at hn
      by_cases low : n < lucasTerm (k+3)
      · obtain ⟨len, good, value⟩ := previous.1 n low
        rw [greedyWidth, if_pos low, value_snoc_false, value, valid_snoc_false]
        exact ⟨by simp [len], good, rfl⟩
      · have hrem : n - lucasTerm (k+3) < lucasTerm (k+2) := by omega
        obtain ⟨len, good, value⟩ := earlier.1 _ hrem
        rw [greedyWidth, if_neg low, value_snoc_pair, value, valid_snoc_false_true (by omega)]
        refine ⟨by simp [len], good, ?_⟩
        rw [len, show k+2+1 = k+3 by omega]
        omega
    · intro digits len valid
      obtain ⟨ds, b, rfl⟩ := snoc_exists (ds := digits) (by intro h; simp [h] at len)
      cases b
      · have length : ds.length = k+3 := by simp at len; omega
        obtain ⟨less, eq⟩ := previous.2 ds length ((valid_snoc_false ds).1 valid)
        change lucasValue ds < lucasTerm (k+3) at less
        rw [value_snoc_false, greedyWidth, if_pos less, eq]
        exact ⟨by change lucasValue ds < lucasTerm (k+4); omega, rfl⟩
      · obtain ⟨tail, bb, rfl⟩ := snoc_exists (ds := ds) (by intro h; simp [h] at len)
        have grouped : ValidLucas (tail ++ [bb,true]) := by
          rw [List.append_assoc] at valid
          exact valid
        have bbzero : bb = false := last_pair_false grouped.1
        subst bb
        have length : tail.length = k+2 := by simp at len; omega
        obtain ⟨less, eq⟩ := earlier.2 tail length ((valid_snoc_false_true (by omega)).1 grouped)
        have sum : lucasValue (tail ++ [false] ++ [true]) =
          lucasValue tail + lucasTerm (k+3) := by
          rw [List.append_assoc]
          change lucasValue (tail ++ [false,true]) = _
          rw [value_snoc_pair, length]
        have high : ¬ lucasValue tail + lucasTerm (k+3) < lucasTerm (k+3) := by omega
        rw [sum, greedyWidth, if_neg high, Nat.add_sub_cancel, eq, List.append_assoc]
        exact ⟨by change lucasValue tail + lucasTerm (k+3) < lucasTerm (k+4); omega, rfl⟩


private theorem lucas_positive (j : Nat) : 0 < lucasTerm j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih0 ih1 =>
    change 0 < lucasTerm (j+1) + lucasTerm j
    omega

private theorem width_large (n : Nat) : n < lucasTerm (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n+1 < lucasTerm (n+2) + lucasTerm (n+1)
    have := lucas_positive (n+1)
    omega

private def trimLeading : List Bool → List Bool
  | false :: ds => trimLeading ds
  | ds => ds

private theorem trimLeading_spec (ds : List Bool) :
    ∃ k, ds = List.replicate k false ++ trimLeading ds ∧
      (trimLeading ds = [] ∨ (trimLeading ds).head? = some true) := by
  induction ds with
  | nil => exact ⟨0, rfl, Or.inl rfl⟩
  | cons b ds ih =>
    cases b
    · obtain ⟨k, eq, good⟩ := ih
      refine ⟨k+1, ?_, good⟩
      simpa [List.replicate_succ, trimLeading] using congrArg (false :: ·) eq
    · exact ⟨0, rfl, Or.inr rfl⟩

/-- The greedy expansion, starting with a width that contains every
    Lucas term which can occur, and discarding high zeros. -/
def greedyLucas (n : Nat) : List Bool :=
  (trimLeading (greedyWidth n n).reverse).reverse

private theorem greedy_padding (n : Nat) :
    ∃ k, greedyWidth n n = greedyLucas n ++ List.replicate k false ∧
      (greedyLucas n = [] ∨ (greedyLucas n).getLast? = some true) := by
  obtain ⟨k, eq, good⟩ := trimLeading_spec (greedyWidth n n).reverse
  refine ⟨k, ?_, ?_⟩
  · simpa [greedyLucas, List.reverse_append, List.reverse_replicate] using congrArg List.reverse eq
  · rcases good with good | good
    · exact Or.inl (by simp [greedyLucas, good])
    · obtain ⟨tail, tailEq⟩ := List.head?_eq_some_iff.mp good
      exact Or.inr (by simp [greedyLucas, tailEq, List.getLast?_append])

private theorem valid_padding (ds : List Bool) (k : Nat) :
    ValidLucas (ds ++ List.replicate k false) ↔ ValidLucas ds := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : List.replicate (k+1) false = List.replicate k false ++ [false] :=
      List.replicate_succ'
    rw [eq, ← List.append_assoc, valid_snoc_false, ih]

theorem greedyLucas_spec (n : Nat) : MinimalLucas (greedyLucas n) ∧ lucasValue (greedyLucas n) = n := by
  obtain ⟨_, valid, value⟩ := (width_correct n).1 n (width_large n)
  obtain ⟨k, eq, lead⟩ := greedy_padding n
  rw [eq, valid_padding] at valid
  rw [eq, lucasValue_append_zeros] at value
  exact ⟨⟨valid, lead⟩, value⟩

theorem greedyLucas_noAdjacent (n : Nat) : NoAdjacent (greedyLucas n) :=
  valid_no_adjacent (greedyLucas_spec n).1.1

theorem valid_lowRule {ds : List Bool} (valid : ValidLucas ds)
    (units : ds[0]?.getD false = true) :
    ds[1]?.getD false = false ∧ ds[2]?.getD false = false := by
  refine ⟨?_, valid.2 units⟩
  match ds with
  | [] => simp at units
  | [_] => rfl
  | a :: b :: tail =>
    have a1 : a = true := by simpa using units
    have b0 : b = false := by simpa [separated, a1] using (List.isChain_cons_cons.mp valid.1).1
    simpa using b0

theorem greedyLucas_lowRule (n : Nat) :
    (greedyLucas n)[0]?.getD false = true →
      (greedyLucas n)[1]?.getD false = false ∧ (greedyLucas n)[2]?.getD false = false :=
  valid_lowRule (greedyLucas_spec n).1.1


theorem greedyLucas_nonempty {n : Nat} (hn : 0 < n) : greedyLucas n ≠ [] := by
  intro empty
  have value := (greedyLucas_spec n).2
  rw [empty] at value
  change 0 = n at value
  omega

private theorem trimLeading_padding (k : Nat) (ds : List Bool) :
    trimLeading (List.replicate k false ++ ds) = trimLeading ds := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, trimLeading] using ih

private theorem trimLeading_minimal {ds : List Bool} (h : MinimalLucas ds) :
    trimLeading ds.reverse = ds.reverse := by
  rcases h.2 with rfl | last
  · rfl
  · obtain ⟨pre, b, rfl⟩ := snoc_exists (ds := ds) (by intro eq; simp [eq] at last)
    have hb : b = true := by simpa [List.getLast?_append] using last
    subst b
    rw [List.reverse_append]
    rfl

/-- The minimal representation is unique. In particular, the legal
    words are exactly the outputs of the greedy rule. -/
theorem greedyLucas_eq_of_minimal {ds : List Bool} (h : MinimalLucas ds) :
    greedyLucas (lucasValue ds) = ds := by
  let other := greedyLucas (lucasValue ds)
  have hOther : MinimalLucas other := (greedyLucas_spec _).1
  have sameValue : lucasValue other = lucasValue ds := (greedyLucas_spec _).2
  let k := other.length + ds.length
  let padding := fun bits : List Bool => k+2-bits.length
  let padded := fun bits : List Bool => bits ++ List.replicate (padding bits) false
  have size₁ : (padded other).length = k+2 := by simp [padded, padding, k]; omega
  have size₂ : (padded ds).length = k+2 := by simp [padded, padding, k]; omega
  have form₁ := (width_correct k).2 _ size₁ ((valid_padding _ _).2 hOther.1)
  have form₂ := (width_correct k).2 _ size₂ ((valid_padding _ _).2 h.1)
  have paddedEq : padded other = padded ds := by
    rw [← form₁.2, ← form₂.2]
    simp [padded, lucasValue_append_zeros, sameValue]
  have reverseEq := congrArg (fun bits => (trimLeading bits.reverse).reverse) paddedEq
  simpa [padded, List.reverse_append, List.reverse_replicate, trimLeading_padding,
    trimLeading_minimal hOther, trimLeading_minimal h] using reverseEq

/-- The original Lucas-odd predicate on positive integers. -/
def SourceLucasOdd (n : Nat) : Prop := 0 < n ∧ LucasOdd (greedyLucas n)

theorem source_lucas_odd_iff (n : Nat) :
    SourceLucasOdd n ↔ 0 < n ∧ EndsLucasOdd (greedyLucas n) := by
  constructor
  · rintro ⟨hn,odd⟩
    exact ⟨hn, (lucas_odd_iff_ending (greedyLucas_nonempty hn) (greedyLucas_spec n).1).mp odd⟩
  · rintro ⟨hn,odd⟩
    exact ⟨hn, (lucas_odd_iff_ending (greedyLucas_nonempty hn) (greedyLucas_spec n).1).mpr odd⟩

/-- The source predicate implies one of the padded suffixes used by the
    quadratic error bounds. -/
theorem source_lucas_odd_padded {n : Nat} (odd : SourceLucasOdd n) :
    ∃ k, OddSuffix (greedyLucas n ++ List.replicate k false) := by
  have ending := ((source_lucas_odd_iff n).mp odd).2
  have valid := (greedyLucas_spec n).1.1
  rcases ending with ⟨tail, eq⟩ | ⟨tail, eq⟩
  · have head : (greedyLucas n)[0]?.getD false = true := by rw [eq]; rfl
    have low := valid_lowRule valid head
    obtain ⟨rest, pad⟩ := first_padded_shape (greedyLucas n) head low.1 low.2
    exact ⟨3, rest, Or.inl pad⟩
  · have digitFour : (greedyLucas n)[4]?.getD false = false := by
      rw [eq]
      cases tail with
      | nil => rfl
      | cons b rest =>
        have sep : separated true b :=
          (List.isChain_iff_forall_rel_of_append_cons_cons.mp valid.1)
            (show greedyLucas n = [false,true,false] ++ true :: b :: rest from eq)
        have bzero : b = false := by simpa [separated] using sep
        exact bzero
    obtain ⟨rest, pad⟩ := second_padded_shape (greedyLucas n)
      (by rw [eq]; rfl) (by rw [eq]; rfl) (by rw [eq]; rfl) (by rw [eq]; rfl) digitFour
    exact ⟨5, rest, Or.inr pad⟩

end FrontierMath.OeisA399306
