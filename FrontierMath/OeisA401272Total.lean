import FrontierMath.OeisA401272

namespace FrontierMath.A401272

private theorem sublist_sum_le {xs ys : List Nat} (h : xs.Sublist ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | slnil => decide
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

/-- Each positive multiple of twelve has five proper divisors with sum
sixteen times the multiplier. -/
theorem abundant_twelve_mul {h : Nat} (hp : 0 < h) : ProperDivisorAbundant (12*h) := by
  let small := [h,2*h,3*h,4*h,6*h]
  let ds := (List.range (12*h)).filter fun d => d ∣ 12*h
  have hs : small.Pairwise (· < ·) := by simp [small]; omega
  have hds : ds.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmem : ∀ z ∈ small, z ∈ ds := by
    intro z hz
    simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hz
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_range.mpr
      omega
    · apply decide_eq_true
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact Nat.dvd_mul_left _ 12
      · exact Nat.mul_dvd_mul_right (by decide : 2 ∣ 12) h
      · exact Nat.mul_dvd_mul_right (by decide : 3 ∣ 12) h
      · exact Nat.mul_dvd_mul_right (by decide : 4 ∣ 12) h
      · exact Nat.mul_dvd_mul_right (by decide : 6 ∣ 12) h
  have bound := sublist_sum_le (sublist_of_sorted_subset hs hds hmem)
  change 12*h < ds.sum
  simp only [small, List.sum_cons, List.sum_nil, Nat.add_zero] at bound
  omega

private theorem sum_twelves (xs : List Nat) :
    (xs.map (12*·)).sum = 12*xs.sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.mul_add]

theorem admissible_exists {n : Nat} (hn : 0 < n) : ∃ total, Admissible n total := by
  let ks := (List.range n).map Nat.succ
  let xs := ks.map (12*·)
  have hmul : xs.sum = 12*ks.sum := sum_twelves ks
  have hpos : 0 < ks.sum := by
    cases n with
    | zero => omega
    | succ n =>
      simp only [ks, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  refine ⟨xs.sum, hmul ▸ abundant_twelve_mul hpos, xs, by simp [xs,ks], ?_, ?_, rfl⟩
  · apply List.pairwise_map.mpr
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (fun h => by omega)
  · intro z hz
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    exact abundant_twelve_mul (Nat.succ_pos i)

private theorem least_witness {P : Nat → Prop} {x : Nat} (hx : P x) :
    ∃ t, P t ∧ ∀ s, P s → t ≤ s := by
  classical
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : ∃ s < x, P s
    · obtain ⟨s,hs,hp⟩ := h
      exact ih s hs hp
    · exact ⟨x,hx,fun s hs => Nat.le_of_not_gt (fun ht => h ⟨s,ht,hs⟩)⟩

/-- The relational specification defines exactly one sequence value at every
positive index. -/
theorem term_exists_unique {n : Nat} (hn : 0 < n) :
    ∃ t, IsTerm n t ∧ ∀ s, IsTerm n s → s = t := by
  obtain ⟨x,hx⟩ := admissible_exists hn
  obtain ⟨t,ht,hmin⟩ := least_witness hx
  exact ⟨t, ⟨hn,ht,hmin⟩, fun s hs => Nat.le_antisymm (hs.2.2 t ht) (hmin s hs.2.1)⟩

/-- The positive-indexed sequence, with its value selected from the unique
minimum at each index. -/
noncomputable def sequenceValue (n : Nat) (hn : 0 < n) : Nat :=
  Classical.choose (term_exists_unique hn)

theorem isTerm_sequenceValue (n : Nat) (hn : 0 < n) : IsTerm n (sequenceValue n hn) :=
  (Classical.choose_spec (term_exists_unique hn)).1

theorem least_odd_sequence_value :
    sequenceValue 239 (by decide) = 118965 ∧
    ∀ n (hn : 0 < n), sequenceValue n hn % 2 = 1 → 118965 ≤ sequenceValue n hn := by
  constructor
  · exact ((Classical.choose_spec (term_exists_unique (n := 239) (by decide))).2
      118965 least_odd_term.1).symm
  · intro n hn hodd
    exact least_odd_term.2.2 n _ (isTerm_sequenceValue n hn) hodd

end FrontierMath.A401272
