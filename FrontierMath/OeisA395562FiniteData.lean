import FrontierMath.OeisA395562Root
import FrontierMath.OeisA395562Rank

open scoped BigOperators

set_option maxRecDepth 10000

namespace FrontierMath.OeisA395562

/-- The truncated Möbius rank formula. Seventy-two is enough for X ≤ 2^72. -/
def rankThrough72 (x : ℕ) : ℤ :=
  1 - ∑ k ∈ Finset.Icc 2 72,
    ArithmeticFunction.moebius k * ((floorRoot k x : ℤ) - 1)

/-- The sum of exact integer roots over the exponents 2 through 72. -/
def rootsThrough72 (x : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 2 72, if floorRoot k x ^ k = x then floorRoot k x else 0

/-- Logarithmic cutoffs for the five cases in the large-value exclusion. -/
def cutoff (e : ℕ) : ℕ :=
  if e = 6 then 48
  else if e % 2 ≠ 0 then 42
  else if e % 3 ≠ 0 then 36
  else if e % 4 = 0 then 42
  else if e % 5 = 0 then 54
  else 72

theorem cutoff_le (e : ℕ) : cutoff e ≤ 72 := by
  unfold cutoff
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

private def exponentList : List ℕ := List.range' 2 71

private theorem exponentList_toFinset : exponentList.toFinset = Finset.Icc 2 72 := by
  ext k
  simp only [exponentList, List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
  omega

-- Tabulation keeps repeated evaluations of arithmetic-function instances out of
-- the finite certificate. The complete table is checked below.
private def weights : Array ℤ :=
  #[0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 1, 0, -1, -1, -1, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 1, -1, -1, 0]

private theorem weights_checked :
    exponentList.all (fun k => decide (weights[k]! = ArithmeticFunction.moebius k)) =
      true := by
  decide +kernel

private def fastRank (x : ℕ) : ℤ :=
  1 - (exponentList.map fun k =>
    let w := weights[k]!
    if w = 0 then 0 else w * ((floorRoot k x : ℤ) - 1)).sum

private def fastRoots (x : ℕ) : ℕ :=
  (exponentList.map fun k =>
    let r := floorRoot k x
    if r ^ k = x then r else 0).sum

private theorem fastRank_eq (x : ℕ) : fastRank x = rankThrough72 x := by
  unfold fastRank rankThrough72
  have hn : exponentList.Nodup := List.nodup_range' 1
  rw [← List.sum_toFinset _ hn, exponentList_toFinset]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hmem : k ∈ exponentList := List.mem_toFinset.mp (exponentList_toFinset.symm ▸ hk)
  have h := of_decide_eq_true (List.all_eq_true.mp weights_checked k hmem)
  rw [h]
  dsimp only
  split <;> simp_all

private theorem fastRoots_eq (x : ℕ) : fastRoots x = rootsThrough72 x := by
  unfold fastRoots rootsThrough72
  have hn : exponentList.Nodup := List.nodup_range' 1
  rw [← List.sum_toFinset _ hn, exponentList_toFinset]

private def checkPair (e b : ℕ) : Bool :=
  let x := b ^ e
  decide (fastRank x = fastRoots x ↔ x = 81)

private def allPairs : List (ℕ × ℕ) :=
  (List.range' 4 69).flatMap fun e =>
    (List.range' 2 (floorRoot e (2 ^ cutoff e) - 1)).map fun b => (e, b)

private def batch (i : ℕ) : List (ℕ × ℕ) :=
  (allPairs.drop (32 * i)).take 32

def checkBatch (i : ℕ) : Bool :=
  (batch i).all fun p => checkPair p.1 p.2

private theorem allPairs_length : allPairs.length = 1318 := by decide +kernel

private theorem checked_pair
    (cert : ∀ i, i < 42 → checkBatch i = true) {e b : ℕ} (hmem : (e, b) ∈ allPairs) :
    checkPair e b = true := by
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
  let i := j / 32
  let r := j % 32
  have hjir : 32 * i + r = j := by omega
  have hi : i < 42 := by
    rw [allPairs_length] at hj
    omega
  have hr : r < 32 := by omega
  have hg : (batch i)[r]? = some (e, b) := by
    rw [batch, List.getElem?_take_of_lt hr, List.getElem?_drop, hjir,
      List.getElem?_eq_getElem hj, hget]
  obtain ⟨hlt, hg⟩ := List.getElem?_eq_some_iff.mp hg
  have hm : (e, b) ∈ batch i := hg ▸ List.getElem_mem hlt
  exact List.all_eq_true.mp (cert i hi) (e, b) hm

/-- Full finite enumeration at the cutoff for each maximal exponent. -/
theorem finite_classification_certified
    (cert : ∀ i, i < 42 → checkBatch i = true) {e b : ℕ} (he : 4 ≤ e) (hb : 2 ≤ b)
    (hcut : b ^ e ≤ 2 ^ cutoff e) :
    (rankThrough72 (b ^ e) = rootsThrough72 (b ^ e) ↔ b ^ e = 81) := by
  have he73 : e < 73 := by
    by_contra! h
    have hh : 2 ^ 73 ≤ b ^ e :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_left hb e)
    have hu : 2 ^ cutoff e ≤ 2 ^ 72 := Nat.pow_le_pow_right (by decide) (cutoff_le e)
    omega
  have hb' : b < floorRoot e (2 ^ cutoff e) + 1 := by
    by_contra! h
    have h₀ := (floorRoot_spec (k := e) (x := 2 ^ cutoff e) (by omega)).2
    have h₁ := Nat.pow_le_pow_left h e
    omega
  have hmem : (e, b) ∈ allPairs := by
    apply List.mem_flatMap.mpr
    refine ⟨e, ?_, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
    · simp only [List.mem_range'_1]
      omega
    · simp only [List.mem_range'_1]
      omega
  simpa only [checkPair, decide_eq_true_eq, fastRank_eq, fastRoots_eq] using checked_pair cert hmem

theorem rank81 : rankThrough72 81 = 12 := by rw [← fastRank_eq]; decide +kernel

end FrontierMath.OeisA395562
