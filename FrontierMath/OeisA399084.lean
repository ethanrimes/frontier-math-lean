import Std

/-! The block-length conjecture in OEIS A399084. -/
namespace FrontierMath.OeisA399084

structure State where
  current : Nat
  seen : Nat → Bool

def step (state : State) : State :=
  let previous := state.current - 1
  let next := if state.seen previous then state.current + state.current.sqrt else previous
  ⟨next, fun z => decide (z = next) || state.seen z⟩

def run : Nat → State → State
  | 0, state => state
  | n + 1, state => step (run n state)

/-- The definition of A399084 sets the first two terms to 0 and 1. -/
def stateAt : Nat → State
  | 0 => ⟨0, fun z => decide (z = 0)⟩
  | n + 1 => run n ⟨1, fun z => decide (z ≤ 1)⟩

def a (n : Nat) : Nat := (stateAt n).current

/-- The prefix has visited exactly the interval from 0 to its current value. -/
def full (h : Nat) : State := ⟨h, fun z => decide (z ≤ h)⟩

private def descent (h m j : Nat) : State :=
  ⟨h + m - j, fun z => decide (z ≤ h ∨ h + m - j ≤ z ∧ z ≤ h + m)⟩

private theorem stateAt_add {h : Nat} (positive : 0 < h) (j : Nat) :
    stateAt (h + j) = run j (stateAt h) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he : stateAt (h + j + 1) = step (stateAt (h + j)) := by
      obtain ⟨k, hk⟩ : ∃ k, h + j = k + 1 := ⟨h + j - 1, by omega⟩
      rw [hk]
      rfl
    rw [Nat.add_succ, he, ih]
    rfl

private theorem run_descent {h m : Nat} (root : h.sqrt = m) :
    ∀ j < m, run (j + 1) (full h) = descent h m j := by
  intro j
  induction j with
  | zero =>
    intro _
    have used : h - 1 ≤ h := by omega
    simp only [run, step, full, decide_eq_true used, if_true, root, descent, Nat.sub_zero]
    congr 1
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  | succ j ih =>
    intro hj
    have before := ih (by omega)
    have fresh : ¬ (h + m - j - 1 ≤ h ∨
        h + m - j ≤ h + m - j - 1 ∧ h + m - j - 1 ≤ h + m) := by omega
    rw [run, before]
    simp only [step, descent, decide_eq_false fresh, Bool.false_eq_true, if_false]
    have eq : h + m - j - 1 = h + m - (j + 1) := by omega
    rw [eq]
    congr 1
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

private theorem run_pair {h m : Nat} (root : h.sqrt = m) (nextRoot : (h + 1).sqrt = m)
    (positive : 0 < m) : run (m + 1) (full h) = full (h + m + 1) := by
  have before := run_descent root (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at before
  have eq : h + m - (m - 1) = h + 1 := by omega
  rw [run, before]
  simp only [descent, eq, step, Nat.add_sub_cancel, Nat.le_refl, true_or, decide_true,
    if_true, nextRoot, full]
  rw [show h + 1 + m = h + m + 1 by omega]
  congr 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

def start (m : Nat) : Nat := m * m + m - 2

private theorem start_pos {m : Nat} (hm : 2 ≤ m) : 0 < start m := by
  unfold start
  have : 2 ≤ m * m := Nat.le_trans (by omega : 2 ≤ m * 1) (Nat.mul_le_mul_left m (by omega))
  omega

private theorem start_next {m : Nat} (hm : 2 ≤ m) :
    start (m + 1) = start m + 2 * (m + 1) := by
  unfold start
  have e₁ : m * m + m ≥ 2 := by omega
  have e₂ : (m + 1) * (m + 1) + (m + 1) ≥ 2 := by omega
  have e₃ : (m + 1) * (m + 1) + (m + 1) = m * m + m + 2 * (m + 1) := by simp [Nat.add_mul, Nat.mul_add]; omega
  omega

private theorem eq_sqrt {x m : Nat} (lower : m * m ≤ x) (upper : x < (m + 1) * (m + 1)) :
    x.sqrt = m := by
  have hs := Nat.sqrt_le x
  have ht : x < (x.sqrt + 1) * (x.sqrt + 1) := Nat.lt_succ_sqrt x
  by_cases hm : x.sqrt < m
  · have contra : (x.sqrt + 1) * (x.sqrt + 1) ≤ m * m :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · by_cases hn : m < x.sqrt
    · have contra : (m + 1) * (m + 1) ≤ x.sqrt * x.sqrt :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · omega

private theorem sqrt_pair {m : Nat} (hm : 2 ≤ m) {h : Nat}
    (hh : h = start m ∨ h = start m + m + 1) :
    h.sqrt = m ∧ (h + 1).sqrt = m := by
  have e : m * m + m ≥ 2 := by omega
  have e' : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by simp [Nat.add_mul, Nat.mul_add]; omega
  unfold start at hh
  have low : m * m ≤ h := by omega
  have high : h + 1 < (m + 1) * (m + 1) := by omega
  exact ⟨eq_sqrt low (by omega), eq_sqrt (by omega) high⟩

private theorem pair_full {h m : Nat} (positive : 0 < h) (hm : 0 < m)
    (roots : h.sqrt = m ∧ (h + 1).sqrt = m) (hs : stateAt h = full h) :
    stateAt (h + m + 1) = full (h + m + 1) := by
  rw [Nat.add_assoc, stateAt_add positive, hs, run_pair roots.1 roots.2 hm]
  rw [Nat.add_assoc]

private theorem small_roots : Nat.sqrt 1 = 1 ∧ Nat.sqrt 2 = 1 ∧ Nat.sqrt 3 = 1 :=
  ⟨eq_sqrt (by decide) (by decide), eq_sqrt (by decide) (by decide),
    eq_sqrt (by decide) (by decide)⟩

private theorem full_at_four : stateAt 4 = full 4 := by
  obtain ⟨s1, s2, s3⟩ := small_roots
  simp [stateAt, run, step, full, s1, s2, s3]
  congr 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem full_at_start {m : Nat} (hm : 2 ≤ m) : stateAt (start m) = full (start m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  clear hm
  induction k with
  | zero => exact full_at_four
  | succ k ih =>
    have hm : 2 ≤ k + 2 := by omega
    have hf := pair_full (start_pos hm) (by omega) (sqrt_pair hm (Or.inl rfl)) ih
    have hs := pair_full (h := start (k + 2) + (k + 2) + 1) (by omega) (by omega)
      (sqrt_pair hm (Or.inr rfl)) hf
    rw [show k + 1 + 2 = k + 2 + 1 by omega, start_next hm]
    rw [show start (k + 2) + 2 * (k + 2 + 1) =
        start (k + 2) + (k + 2) + 1 + (k + 2) + 1 by omega]
    exact hs

/-- Starting just after index h gives m descending terms and a singleton. -/
def PairAt (h m : Nat) : Prop :=
  a h = h ∧ (∀ j < m, a (h + 1 + j) = h + m - j) ∧ a (h + m + 1) = h + m + 1

private theorem pair_pattern {h m : Nat} (positive : 0 < h) (hm : 0 < m)
    (roots : h.sqrt = m ∧ (h + 1).sqrt = m) (hs : stateAt h = full h) :
    PairAt h m := by
  unfold PairAt
  refine ⟨by simp [a, hs, full], ?_, ?_⟩
  · intro j hj
    rw [show h + 1 + j = h + (j + 1) by omega]
    simp [a, stateAt_add positive, hs, run_descent roots.1 j hj, descent]
  · simp [a, pair_full positive hm roots hs, full]

/-- The five initial singleton blocks, followed by two pairs (m, 1)
    for each successive m ≥ 2. The start of the next pair is the end of the previous one. -/
theorem block_length_conjecture :
    (∀ n < 5, a n = n) ∧
    ∀ m ≥ 2, PairAt (start m) m ∧ PairAt (start m + m + 1) m ∧
      start (m + 1) = start m + 2 * (m + 1) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    obtain ⟨s1, s2, s3⟩ := small_roots
    rcases h with h | h | h | h | h <;> (subst n; simp [a, stateAt, run, step, s1, s2, s3])
  · intro m hm
    have initial := full_at_start hm
    have roots := sqrt_pair hm (Or.inl rfl)
    have h := start_pos hm
    have mid := pair_full h (by omega) roots initial
    exact ⟨pair_pattern h (by omega) roots initial,
      pair_pattern (by omega) (by omega) (sqrt_pair hm (Or.inr rfl)) mid,
      start_next hm⟩

/-- The interval at index s of length len has an increase on each side,
    except at index 0, and decreases strictly throughout its interior. -/
def MaximalDecreasing (s len : Nat) : Prop :=
  0 < len ∧ (s = 0 ∨ a (s - 1) < a s) ∧
    (∀ j, j + 1 < len → a (s + j + 1) < a (s + j)) ∧
    a (s + len - 1) < a (s + len)

private theorem blocks_of_pairs {h m k : Nat} (hm : 2 ≤ m) (hk : 0 < k)
    (first : PairAt h m) (second : PairAt (h + m + 1) k) :
    MaximalDecreasing (h + 1) m ∧ MaximalDecreasing (h + m + 1) 1 := by
  obtain ⟨head, descent, finish⟩ := first
  have top := descent 0 (by omega)
  have bottom := descent (m - 1) (by omega)
  have next := second.2.1 0 hk
  have bottom_index : h + 1 + (m - 1) = h + m := by omega
  rw [Nat.add_zero, Nat.sub_zero] at top next
  rw [bottom_index, show h + m - (m - 1) = h + 1 by omega] at bottom
  constructor
  · refine ⟨by omega, Or.inr ?_, ?_, ?_⟩
    · rw [Nat.add_sub_cancel, head, top]
      omega
    · intro j hj
      rw [Nat.add_assoc, descent (j + 1) hj, descent j (by omega)]
      omega
    · rw [show h + 1 + m - 1 = h + m by omega,
        show h + 1 + m = h + m + 1 by omega, bottom, finish]
      omega
  · refine ⟨by omega, Or.inr ?_, ?_, ?_⟩
    · rw [Nat.add_sub_cancel, bottom, finish]
      omega
    · intro j hj
      omega
    · rw [Nat.add_sub_cancel, finish, next]
      omega

/-- Each of the indicated intervals is a maximal decreasing run. -/
theorem maximal_blocks (m : Nat) (hm : 2 ≤ m) :
    MaximalDecreasing (start m + 1) m ∧
    MaximalDecreasing (start m + m + 1) 1 ∧
    MaximalDecreasing (start m + m + 1 + 1) m ∧
    MaximalDecreasing (start (m + 1)) 1 := by
  obtain ⟨first, second, shift⟩ := block_length_conjecture.2 m hm
  have next := (block_length_conjecture.2 (m + 1) (by omega)).1
  have eq : start m + m + 1 + m + 1 = start (m + 1) := by omega
  obtain ⟨one, two⟩ := blocks_of_pairs hm (by omega) first second
  rw [← eq] at next
  obtain ⟨three, four⟩ := blocks_of_pairs hm (by omega) second next
  exact ⟨one, two, three, eq ▸ four⟩

theorem initial_singletons {n : Nat} (hn : n < 5) : MaximalDecreasing n 1 := by
  have h := block_length_conjecture.1
  refine ⟨by omega, ?_, ?_, ?_⟩
  · by_cases zero : n = 0
    · exact Or.inl zero
    · exact Or.inr (by rw [h _ (by omega), h _ hn]; omega)
  · intro j hj
    omega
  · rw [Nat.add_sub_cancel, h _ hn]
    by_cases last : n = 4
    · subst n
      have first := (block_length_conjecture.2 2 (by omega)).1.2.1 0 (by omega)
      exact (show a 5 = 6 from first) ▸ (by decide : 4 < 6)
    · rw [h _ (by omega)]
      omega

/-- Every term belongs to an initial singleton or to one of the four
    maximal blocks indexed by a value of m. -/
theorem blocks_cover (n : Nat) :
    n < 5 ∨ ∃ m, 2 ≤ m ∧ start m < n ∧ n ≤ start (m + 1) := by
  have cover : ∀ k, n ≤ start (k + 2) →
      n < 5 ∨ ∃ m, 2 ≤ m ∧ start m < n ∧ n ≤ start (m + 1) := by
    intro k
    induction k with
    | zero =>
      intro hn
      exact Or.inl (Nat.lt_succ_of_le hn)
    | succ k ih =>
      intro hn
      by_cases before : n ≤ start (k + 2)
      · exact ih before
      · exact Or.inr ⟨k + 2, by omega, by omega,
          (congrArg start (by omega : k + 1 + 2 = k + 2 + 1)) ▸ hn⟩
  apply cover n
  unfold start
  omega

end FrontierMath.OeisA399084
