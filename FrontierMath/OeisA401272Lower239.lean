import FrontierMath.OeisA401272Master
import FrontierMath.OeisA401272Prefix

namespace FrontierMath.A401272

private theorem sum_mod_two_of_unique_odd (xs : List Nat) (hn : xs.Nodup)
    (hpar : ∀ x ∈ xs, x % 2 = 1 ↔ x = 945) :
    xs.sum % 2 = if 945 ∈ xs then 1 else 0 := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    obtain ⟨hx, hr⟩ := List.nodup_cons.mp hn
    have hrest := ih hr (fun y hy => hpar y (List.mem_cons_of_mem _ hy))
    by_cases heq : x = 945
    · subst x
      have hz : rest.sum % 2 = 0 := by simpa [hx] using hrest
      simp only [List.sum_cons, List.mem_cons, true_or, if_true]
      omega
    · have hxEven : x % 2 = 0 := by
        have : x % 2 ≠ 1 := fun h => heq ((hpar x List.mem_cons_self).mp h)
        omega
      rw [List.sum_cons, Nat.add_mod, hxEven, Nat.zero_add, Nat.mod_mod]
      simpa [List.mem_cons, Ne.symm heq] using hrest

private theorem no_smaller_at_239_from_bounds (xs : List Nat) (hn : xs.Nodup)
    (h945 : 945 ∈ xs)
    (hlo : 118943 ≤ xs.sum)
    (hm : ∀ x ∈ xs, x % 2 = 1 ↔ x = 945)
    (hwindow : ∀ i : Fin 11, ¬ Abundant (118943 + 2 * i.val))
    (hab : Abundant xs.sum) :
    118965 ≤ xs.sum := by
  have oddSum : xs.sum % 2 = 1 := by
    simpa [h945] using sum_mod_two_of_unique_odd xs hn hm
  by_cases hgoal : 118965 ≤ xs.sum
  · exact hgoal
  · let i : Fin 11 := ⟨(xs.sum - 118943) / 2, by omega⟩
    have heq : 118943 + 2 * i.val = xs.sum := by
      dsimp [i]
      omega
    exact False.elim (hwindow i (heq ▸ hab))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem master238_sum : (master.take 238).sum = 117971 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem master239_sum : (master.take 239).sum = 118943 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem master240_sum : (master.take 240).sum = 119921 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem master239_length : 239 ≤ master.length := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem only_945_is_small_odd :
    (master.all fun x => decide (x ≤ 993 → x % 2 = 1 → x = 945)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem odd_window_nonabundant :
    ∀ i : Fin 11, ¬ Abundant (118943 + 2 * i.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- No smaller abundant integer can be a sum of 239 distinct abundant integers. -/
theorem no_smaller_at_239 (xs : List Nat) (hs : xs.Pairwise (· < ·))
    (hlen : xs.length = 239) (ha : ∀ x ∈ xs, Abundant x) (hab : Abundant xs.sum) :
    118965 ≤ xs.sum := by
  by_cases hgoal : 118965 ≤ xs.sum
  · exact hgoal
  · have ht : xs.sum < 118965 := by omega
    have hlow := prefix_sum_lower master xs master_sorted hs ha master_cover
      (by simpa only [hlen] using master239_length)
    rw [hlen, master239_sum] at hlow
    have h945 : 945 ∈ xs := by
      apply force_mem_prefix_of_lt master xs master_sorted hs ha master_cover (show Abundant 945 by decide +kernel)
      rw [hlen, master240_sum]
      omega
    have hspar : ∀ x ∈ xs, x % 2 = 1 ↔ x = 945 := by
      intro x hx
      constructor
      · intro ho
        have hbound := member_plus_prefix_le master xs master_sorted hs ha master_cover hx
        rw [hlen, master238_sum] at hbound
        have hxmax : x ≤ 993 := by omega
        have hm : x ∈ master := mem_master.mpr ⟨by omega, ha x hx⟩
        exact of_decide_eq_true ((List.all_eq_true.mp only_945_is_small_odd) x hm) hxmax ho
      · intro he
        subst x
        decide
    exact no_smaller_at_239_from_bounds xs
      (List.nodup_iff_pairwise_ne.mpr (hs.imp fun h => Nat.ne_of_lt h)) h945 hlow
      hspar odd_window_nonabundant hab

end FrontierMath.A401272
