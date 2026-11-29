import Init.Data.List.Sort.Lemmas
import Init.Data.List.Nat.Pairwise
import Lean.Elab.Tactic.Omega

namespace FrontierMath.A401272

private theorem prefix_minimum (master ys : List Nat)
    (hm : master.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hc : ∀ z ∈ ys, z ∈ master ∨ ∀ w ∈ master, w ≤ z) :
    (master.take ys.length).sum ≤ ys.sum := by
  induction ys generalizing master with
  | nil => simp
  | cons y ys ih =>
    cases master with
    | nil => simp
    | cons w ws =>
      have ⟨hwmin,hwstrict⟩ := List.pairwise_cons.mp hm
      have ⟨hymin,hystrict⟩ := List.pairwise_cons.mp hy
      have hwy : w ≤ y := by
        rcases hc y (by simp) with h | h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (hwmin _ h')
        · exact h w (by simp)
      have htail : ∀ z ∈ ys, z ∈ ws ∨ ∀ v ∈ ws, v ≤ z := by
        intro z hz
        rcases hc z (by simp [hz]) with h | h
        · have hne : z ≠ w := by have := hymin _ hz; omega
          exact .inl ((List.mem_cons.mp h).resolve_left hne)
        · exact .inr fun v hv => h v (by simp [hv])
      exact Nat.add_le_add hwy (ih ws hwstrict hystrict htail)

/-- The first k entries of the master list minimize the sum of k distinct
admissible numbers. Admissible values outside the list may exceed its end. -/
theorem prefix_sum_lower {P : Nat → Prop} (master ys : List Nat)
    (hm : master.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hys : ∀ z ∈ ys, P z) (hc : ∀ z, P z → z ∈ master ∨ ∀ w ∈ master, w ≤ z)
    (_hlen : ys.length ≤ master.length) : (master.take ys.length).sum ≤ ys.sum :=
  prefix_minimum master ys hm hy fun z hz => hc z (hys z hz)

theorem strict_mergeSort_of_nodup {xs : List Nat} (h : xs.Nodup) :
    xs.mergeSort.Pairwise (· < ·) := by
  have hle : xs.mergeSort.Pairwise (· ≤ ·) := by
    exact List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by simpa using Nat.le_total a b) xs |>.imp (fun hab => of_decide_eq_true hab)
  have hn : xs.mergeSort.Nodup := (List.mergeSort_perm xs _).nodup_iff.mpr h
  exact (hle.and hn).imp fun ⟨hle,hne⟩ => Nat.lt_of_le_of_ne hle hne

/-- A missing admissible number costs at least the gap to the next unused
master entry: adding it produces one more distinct admissible summand. -/
theorem missing_plus_sum_lower {P : Nat → Prop} (master ys : List Nat)
    (hm : master.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hys : ∀ z ∈ ys, P z) (hc : ∀ z, P z → z ∈ master ∨ ∀ w ∈ master, w ≤ z)
    {x : Nat} (hx : P x) (hmiss : x ∉ ys) :
    (master.take (ys.length + 1)).sum ≤ x + ys.sum := by
  let zs := (x :: ys).mergeSort
  have hp : zs.Perm (x :: ys) := List.mergeSort_perm _ _
  have hs : zs.Pairwise (· < ·) := strict_mergeSort_of_nodup
    (List.nodup_cons.mpr ⟨hmiss,hy.imp (fun h => Nat.ne_of_lt h)⟩)
  have hl := prefix_minimum master zs hm hs (fun z hz => hc z (by
    rcases List.mem_cons.mp (hp.mem_iff.mp hz) with rfl | hm'
    · exact hx
    · exact hys z hm'))
  simpa only [hp.length_eq, hp.sum_nat, List.length_cons, List.sum_cons] using hl

theorem force_mem_prefix_of_lt {P : Nat → Prop} (master ys : List Nat)
    (hm : master.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hys : ∀ z ∈ ys, P z) (hc : ∀ z, P z → z ∈ master ∨ ∀ w ∈ master, w ≤ z)
    {x : Nat} (hx : P x) (hlt : x + ys.sum < (master.take (ys.length+1)).sum) : x ∈ ys := by
  by_cases h : x ∈ ys
  · exact h
  · have := missing_plus_sum_lower master ys hm hy hys hc hx h
    omega

/-- Removing any specified summand leaves one fewer admissible number. -/
theorem member_plus_prefix_le {P : Nat → Prop} (master ys : List Nat)
    (hm : master.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hys : ∀ z ∈ ys, P z) (hc : ∀ z, P z → z ∈ master ∨ ∀ w ∈ master, w ≤ z)
    {x : Nat} (hx : x ∈ ys) :
    x + (master.take (ys.length - 1)).sum ≤ ys.sum := by
  have hp := List.perm_cons_erase hx
  have hl := prefix_minimum master (ys.erase x) hm (hy.sublist List.erase_sublist)
    (fun z hz => hc z (hys z (List.erase_subset hz)))
  rw [List.length_erase_of_mem hx] at hl
  have heq := hp.sum_nat
  simp only [List.sum_cons] at heq
  omega

/-- Ordered containment of finite sets is ordinary list-subsequence containment. -/
theorem sublist_of_sorted_subset {xs ys : List Nat} (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) (h : ∀ z ∈ xs, z ∈ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .slnil
    | cons x xs => have he := h x (by simp); simp at he
  | cons y ys ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      by_cases hxy : x = y
      · subst x
        apply List.Sublist.cons_cons
        apply ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
        intro z hz
        have hn := Nat.ne_of_gt ((List.pairwise_cons.mp hx).1 z hz)
        exact (List.mem_cons.mp (h z (by simp [hz]))).resolve_left hn
      · have hxin := (List.mem_cons.mp (h x (by simp))).resolve_left hxy
        have hyx := (List.pairwise_cons.mp hy).1 x hxin
        apply List.Sublist.cons
        apply ih hx (List.pairwise_cons.mp hy).2
        intro z hz
        have hne : z ≠ y := by
          rcases List.mem_cons.mp hz with rfl | hm
          · exact hxy
          · have := (List.pairwise_cons.mp hx).1 z hm; omega
        exact (List.mem_cons.mp (h z hz)).resolve_left hne

end FrontierMath.A401272
