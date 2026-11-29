import Init.Data.List.Sort.Lemmas
import Init.Data.List.Nat.Pairwise
import Lean.Elab.Tactic.Omega

namespace FrontierMath.A251758

/-- Pointwise comparison of lists of the same length. -/
inductive AlignedLE : List Nat → List Nat → Prop where
  | nil : AlignedLE [] []
  | cons {x y xs ys} : x ≤ y → AlignedLE xs ys → AlignedLE (x :: xs) (y :: ys)

theorem AlignedLE.length_eq {xs ys : List Nat} (h : AlignedLE xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem AlignedLE.of_get {xs ys : List Nat} (hlen : xs.length = ys.length)
    (h : ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) :
    AlignedLE xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      exact .cons (h 0 (by simp) (by simp))
        (ih (by simpa using hlen)
          (fun i hx hy ↦ h (i + 1) (by simpa using hx) (by simpa using hy)))

private def countLE (t : Nat) (xs : List Nat) : Nat :=
  xs.countP (fun x ↦ decide (x ≤ t))

private theorem AlignedLE.countLE_ge {xs ys : List Nat} (h : AlignedLE xs ys) (t : Nat) :
    countLE t ys ≤ countLE t xs := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons x y xs ys hxy _ ih =>
    by_cases hy : y ≤ t
    · have hx := Nat.le_trans hxy hy
      simpa [countLE, hx, hy] using ih
    · by_cases hx : x ≤ t
      · exact Nat.le_trans (by simpa [countLE, hy] using ih)
          (by simp [countLE, hx])
      · simpa [countLE, hx, hy] using ih

private theorem sorted_get_le_iff {xs : List Nat} (hs : xs.Pairwise (· ≤ ·))
    (t i : Nat) (hi : i < xs.length) :
    xs[i] ≤ t ↔ i < countLE t xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have htail := (List.pairwise_cons.mp hs).2
    by_cases hx : x ≤ t
    · cases i with
      | zero => simp [countLE, hx]
      | succ i =>
        simpa [countLE, hx] using ih htail i (by simpa using hi)
    · have hn : ∀ y ∈ x :: xs, ¬ y ≤ t := by
        intro y hy hyt
        rcases List.mem_cons.mp hy with rfl | hys
        · exact hx hyt
        · exact hx (Nat.le_trans ((List.pairwise_cons.mp hs).1 y hys) hyt)
      have hc : countLE t (x :: xs) = 0 :=
        List.countP_eq_zero.mpr fun y hy ↦ by simpa using hn y hy
      simp [hc, hn _ (List.getElem_mem hi)]

private def sortNat (xs : List Nat) : List Nat :=
  xs.mergeSort (fun x y ↦ decide (x ≤ y))

private theorem sortNat_sorted (xs : List Nat) : (sortNat xs).Pairwise (· ≤ ·) := by
  simpa [sortNat] using
    (List.pairwise_mergeSort (le := fun x y : Nat ↦ decide (x ≤ y))
      (fun a b c hab hbc ↦ by simpa using Nat.le_trans (by simpa using hab) (by simpa using hbc))
      (fun a b ↦ by simpa using Nat.le_total a b) xs)

/-- Sorting preserves a pointwise inequality even if the values are reordered differently. -/
theorem alignedLE_mergeSort {xs ys : List Nat} (h : AlignedLE xs ys) :
    AlignedLE (xs.mergeSort (fun x y ↦ decide (x ≤ y)))
      (ys.mergeSort (fun x y ↦ decide (x ≤ y))) := by
  change AlignedLE (sortNat xs) (sortNat ys)
  apply AlignedLE.of_get
  · simpa [sortNat] using h.length_eq
  · intro i hx hy
    let t := (sortNat ys)[i]
    have hc : i < countLE t (sortNat ys) :=
      (sorted_get_le_iff (sortNat_sorted ys) t i hy).mp (Nat.le_refl _)
    have hcount : countLE t (sortNat ys) ≤ countLE t (sortNat xs) := by
      simpa only [countLE, sortNat, List.Perm.countP_eq _ (List.mergeSort_perm _ _)]
        using h.countLE_ge t
    exact (sorted_get_le_iff (sortNat_sorted xs) t i hx).mpr (Nat.lt_of_lt_of_le hc hcount)

end FrontierMath.A251758
