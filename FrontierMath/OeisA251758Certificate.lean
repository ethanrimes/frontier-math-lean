import FrontierMath.OeisA251758Defs

/-! The finite, integer-arithmetic certificate for all compressed exponent patterns. -/

namespace FrontierMath.A251758

/-- Finite positive exponent vectors on prefixes, bounded by their product. -/
def exponentPatterns : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps =>
    [] :: (exponentPatterns ps).flatMap fun tail =>
      ((List.range 10).map (fun i => (i + 1) :: tail)).filter
        fun es => factorProduct ((p :: ps).zip es) < candidate

theorem mem_exponentPatterns {ps es : List Nat}
    (hp : ∀ p ∈ ps, 0 < p)
    (hlen : es.length ≤ ps.length)
    (he : ∀ e ∈ es, 0 < e ∧ e ≤ 10)
    (hprod : factorProduct (ps.zip es) < candidate) :
    es ∈ exponentPatterns ps := by
  induction ps generalizing es with
  | nil =>
    cases es <;> simp_all [exponentPatterns]
  | cons p ps ih =>
    cases es with
    | nil => simp [exponentPatterns]
    | cons e es =>
      have hp₀ := hp p (by simp)
      have htail : factorProduct (ps.zip es) < candidate := by
        have h := Nat.le_mul_of_pos_left (factorProduct (ps.zip es)) (Nat.pow_pos hp₀ (n := e))
        exact Nat.lt_of_le_of_lt h hprod
      have him := ih (fun q hq => hp q (by simp [hq])) (by simpa using hlen)
        (fun j hj => he j (by simp [hj])) htail
      have he₀ := he e (by simp)
      simp only [exponentPatterns, List.mem_cons, List.mem_flatMap, List.mem_filter,
        List.mem_map, List.mem_range, decide_eq_true_eq]
      exact Or.inr ⟨es, him, ⟨e - 1, by omega, by simp [show e - 1 + 1 = e by omega]⟩, hprod⟩

/-- A structural insertion sort is used for kernel reduction of the certificate. -/
private def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

private def isort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (isort xs)

private theorem ins_perm (x : Nat) (xs : List Nat) : (ins x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [ins]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

private theorem isort_perm (xs : List Nat) : (isort xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x _).trans (ih.cons _)

private theorem ins_pairwise (x : Nat) {xs : List Nat} (h : xs.Pairwise (· ≤ ·)) :
    (ins x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [ins]
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp h
    simp only [ins]
    split
    next hxy =>
      exact .cons (by simpa using And.intro hxy (fun a ha => Nat.le_trans hxy (hy a ha))) h
    next hxy =>
      refine .cons (fun a ha => ?_) (ih ht)
      have ha' := (ins_perm x ys).mem_iff.mp ha
      rcases List.mem_cons.mp ha' with rfl | ha'
      · omega
      · exact hy _ ha'

private theorem isort_pairwise (xs : List Nat) : (isort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact ins_pairwise _ ih

private theorem sorted_unique {xs ys : List Nat} (h : xs.Perm ys)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h.nil_eq
  | cons x xs ih =>
    cases ys with
    | nil => simpa using h.eq_nil
    | cons y ys =>
      have hx' : x ∈ y :: ys := h.mem_iff.mp (by simp)
      have hy' : y ∈ x :: xs := h.mem_iff.mpr (by simp)
      have hxy : x = y := by
        rcases List.mem_cons.mp hx' with e | e
        · exact e
        rcases List.mem_cons.mp hy' with f | f
        · exact f.symm
        exact Nat.le_antisymm ((List.pairwise_cons.mp hx).1 y f)
          ((List.pairwise_cons.mp hy).1 x e)
      subst y
      exact congrArg (x :: ·) (ih h.cons_inv (List.pairwise_cons.mp hx).2
        (List.pairwise_cons.mp hy).2)

private theorem isort_eq (xs : List Nat) : isort xs = xs.mergeSort := by
  apply sorted_unique ((isort_perm xs).trans (List.mergeSort_perm xs _).symm) (isort_pairwise xs)
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) xs)

def verifiedPattern (es : List Nat) : Bool :=
  let fs := primeBasis.zip es
  decide (9 * adjacentSum (isort (factorDivisors fs)) ≤ (factorProduct fs)^2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exponentPattern_count : (exponentPatterns primeBasis).length = 333 := by decide +kernel

/-- Batching keeps the peak memory of kernel reduction bounded. The final list equality
checks that these slices cover the enumeration in its original order. -/
private def batch (i : Nat) : List (List Nat) :=
  ((exponentPatterns primeBasis).drop (i*8)).take 8

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem batch00_ok : (batch 0).all verifiedPattern = true := by decide +kernel
private theorem batch01_ok : (batch 1).all verifiedPattern = true := by decide +kernel
private theorem batch02_ok : (batch 2).all verifiedPattern = true := by decide +kernel
private theorem batch03_ok : (batch 3).all verifiedPattern = true := by decide +kernel
private theorem batch04_ok : (batch 4).all verifiedPattern = true := by decide +kernel
private theorem batch05_ok : (batch 5).all verifiedPattern = true := by decide +kernel
private theorem batch06_ok : (batch 6).all verifiedPattern = true := by decide +kernel
private theorem batch07_ok : (batch 7).all verifiedPattern = true := by decide +kernel
private theorem batch08_ok : (batch 8).all verifiedPattern = true := by decide +kernel
private theorem batch09_ok : (batch 9).all verifiedPattern = true := by decide +kernel
private theorem batch10_ok : (batch 10).all verifiedPattern = true := by decide +kernel
private theorem batch11_ok : (batch 11).all verifiedPattern = true := by decide +kernel
private theorem batch12_ok : (batch 12).all verifiedPattern = true := by decide +kernel
private theorem batch13_ok : (batch 13).all verifiedPattern = true := by decide +kernel
private theorem batch14_ok : (batch 14).all verifiedPattern = true := by decide +kernel
private theorem batch15_ok : (batch 15).all verifiedPattern = true := by decide +kernel
private theorem batch16_ok : (batch 16).all verifiedPattern = true := by decide +kernel
private theorem batch17_ok : (batch 17).all verifiedPattern = true := by decide +kernel
private theorem batch18_ok : (batch 18).all verifiedPattern = true := by decide +kernel
private theorem batch19_ok : (batch 19).all verifiedPattern = true := by decide +kernel
private theorem batch20_ok : (batch 20).all verifiedPattern = true := by decide +kernel
private theorem batch21_ok : (batch 21).all verifiedPattern = true := by decide +kernel
private theorem batch22_ok : (batch 22).all verifiedPattern = true := by decide +kernel
private theorem batch23_ok : (batch 23).all verifiedPattern = true := by decide +kernel
private theorem batch24_ok : (batch 24).all verifiedPattern = true := by decide +kernel
private theorem batch25_ok : (batch 25).all verifiedPattern = true := by decide +kernel
private theorem batch26_ok : (batch 26).all verifiedPattern = true := by decide +kernel
private theorem batch27_ok : (batch 27).all verifiedPattern = true := by decide +kernel
private theorem batch28_ok : (batch 28).all verifiedPattern = true := by decide +kernel
private theorem batch29_ok : (batch 29).all verifiedPattern = true := by decide +kernel
private theorem batch30_ok : (batch 30).all verifiedPattern = true := by decide +kernel
private theorem batch31_ok : (batch 31).all verifiedPattern = true := by decide +kernel
private theorem batch32_ok : (batch 32).all verifiedPattern = true := by decide +kernel
private theorem batch33_ok : (batch 33).all verifiedPattern = true := by decide +kernel
private theorem batch34_ok : (batch 34).all verifiedPattern = true := by decide +kernel
private theorem batch35_ok : (batch 35).all verifiedPattern = true := by decide +kernel
private theorem batch36_ok : (batch 36).all verifiedPattern = true := by decide +kernel
private theorem batch37_ok : (batch 37).all verifiedPattern = true := by decide +kernel
private theorem batch38_ok : (batch 38).all verifiedPattern = true := by decide +kernel
private theorem batch39_ok : (batch 39).all verifiedPattern = true := by decide +kernel
private theorem batch40_ok : (batch 40).all verifiedPattern = true := by decide +kernel
private theorem batch41_ok : (batch 41).all verifiedPattern = true := by decide +kernel

theorem allPatterns_verified : (exponentPatterns primeBasis).all verifiedPattern = true := by
  have h : exponentPatterns primeBasis =
      batch 0 ++ batch 1 ++ batch 2 ++ batch 3 ++ batch 4 ++ batch 5 ++
      batch 6 ++ batch 7 ++ batch 8 ++ batch 9 ++ batch 10 ++ batch 11 ++
      batch 12 ++ batch 13 ++ batch 14 ++ batch 15 ++ batch 16 ++ batch 17 ++
      batch 18 ++ batch 19 ++ batch 20 ++ batch 21 ++ batch 22 ++ batch 23 ++
      batch 24 ++ batch 25 ++ batch 26 ++ batch 27 ++ batch 28 ++ batch 29 ++
      batch 30 ++ batch 31 ++ batch 32 ++ batch 33 ++ batch 34 ++ batch 35 ++
      batch 36 ++ batch 37 ++ batch 38 ++ batch 39 ++ batch 40 ++ batch 41 := by decide +kernel
  rw [h]
  simp only [List.all_append,
    batch00_ok, batch01_ok, batch02_ok, batch03_ok, batch04_ok, batch05_ok, batch06_ok,
    batch07_ok, batch08_ok, batch09_ok, batch10_ok, batch11_ok, batch12_ok, batch13_ok,
    batch14_ok, batch15_ok, batch16_ok, batch17_ok, batch18_ok, batch19_ok, batch20_ok,
    batch21_ok, batch22_ok, batch23_ok, batch24_ok, batch25_ok, batch26_ok, batch27_ok,
    batch28_ok, batch29_ok, batch30_ok, batch31_ok, batch32_ok, batch33_ok, batch34_ok,
    batch35_ok, batch36_ok, batch37_ok, batch38_ok, batch39_ok, batch40_ok, batch41_ok, Bool.and_self]

theorem compressed_bound {es : List Nat}
    (hlen : es.length ≤ 8)
    (he : ∀ e ∈ es, 0 < e ∧ e ≤ 10)
    (hprod : factorProduct (primeBasis.zip es) < candidate) :
    9 * adjacentSum (sortedDivisors (primeBasis.zip es)) ≤
      (factorProduct (primeBasis.zip es))^2 := by
  have hm := mem_exponentPatterns (ps := primeBasis) (es := es)
    (by simp [primeBasis]) hlen he hprod
  unfold sortedDivisors
  rw [← isort_eq]
  exact of_decide_eq_true ((List.all_eq_true.mp allPatterns_verified) _ hm)

def candidateFactors : List (Nat × Nat) := primeBasis.zip (List.replicate 8 1)

theorem candidate_product : factorProduct candidateFactors = candidate := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem candidate_sum : adjacentSum (sortedDivisors candidateFactors) = 139494930817713648343 := by
  unfold sortedDivisors
  rw [← isort_eq]
  decide +kernel

theorem candidate_quotient :
    (factorProduct candidateFactors)^2 / adjacentSum (sortedDivisors candidateFactors) = 8 := by
  rw [candidate_product, candidate_sum]
  decide +kernel

end FrontierMath.A251758
