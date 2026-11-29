import FrontierMath.OeisA401272Master
import FrontierMath.OeisA401272Prefix

/-!
# Bounds outside index 239

The even witnesses use the first n − 1 even abundant numbers and an additional
even abundant number. Each row of the certificate verifies its witness and the
exclusion test for its index.
-/

namespace FrontierMath.A401272

private def evenAppendix : Array Nat := #[
  12, 18, 24, 30, 30, 36, 40, 42, 48, 54, 56, 60, 70, 70, 72, 78,
  84, 88, 88, 90, 96, 102, 104, 104, 108, 114, 140, 132, 140, 140, 138, 140,
  144, 150, 156, 162, 176, 168, 176, 176, 180, 186, 192, 198, 200, 200, 204, 210,
  216, 216, 220, 228, 258, 234, 246, 252, 252, 260, 260, 260, 264, 270, 276, 280,
  280, 282, 288, 294, 300, 306, 306, 308, 312, 318, 324, 330, 340, 340, 340, 342,
  348, 354, 352, 354, 360, 366, 368, 368, 372, 378, 384, 400, 390, 392, 416, 408,
  408, 414, 426, 416, 420, 440, 440, 438, 440, 444, 448, 464, 464, 462, 462, 476,
  476, 476, 476, 480, 486, 492, 500, 500, 500, 504, 510, 516, 522, 522, 532, 532,
  540, 544, 544, 546, 552, 560, 560, 560, 564, 570, 576, 580, 580, 582, 588, 594,
  600, 606, 612, 616, 616, 618, 624, 630, 630, 636, 640, 642, 648, 654, 666, 660,
  680, 672, 680, 680, 680, 684, 690, 696, 702, 704, 704, 708, 714, 720, 726, 732,
  736, 736, 738, 744, 748, 748, 750, 756, 762, 762, 768, 770, 774, 780, 784, 792,
  798, 798, 800, 804, 810, 812, 820, 820, 822, 828, 834, 836, 836, 840, 846, 852,
  858, 864, 868, 868, 870, 876, 882, 888, 896, 894, 896, 900, 906, 910, 912, 920,
  920, 924, 930, 930, 936, 940, 952, 952, 952, 954, 960, 966, 972, 990
]

private def evenPrefix (n : Nat) : List Nat := evenMaster.take (n - 1)

private def evenExtra (n : Nat) : Nat := evenAppendix[n - 1]!

private def evenWitness (n : Nat) : List Nat := evenPrefix n ++ [evenExtra n]

private def oddAllowed (t : Nat) : Bool := t % 2 == 0 || !(isAbundant t)

private def lateRange (n : Nat) : List Nat :=
  let lo := (master.take n).sum
  List.range' lo ((evenWitness n).sum + 1 - lo)

private def rowOK (n : Nat) : Bool :=
  isAbundant (evenExtra n) &&
  isAbundant (evenWitness n).sum &&
  (evenPrefix n).all (fun x => x < evenExtra n) &&
  (if n ≤ 230 then decide ((evenWitness n).sum < 945 + (master.take (n - 1)).sum)
    else (lateRange n).all oddAllowed)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def batch (i : Nat) : List Nat :=
  List.range' (30 * i + 1) (min 30 (238 - 30 * i))

private theorem batch0 : (batch 0).all rowOK = true := by decide +kernel
private theorem batch1 : (batch 1).all rowOK = true := by decide +kernel
private theorem batch2 : (batch 2).all rowOK = true := by decide +kernel
private theorem batch3 : (batch 3).all rowOK = true := by decide +kernel
private theorem batch4 : (batch 4).all rowOK = true := by decide +kernel
private theorem batch5 : (batch 5).all rowOK = true := by decide +kernel
private theorem batch6 : (batch 6).all rowOK = true := by decide +kernel
private theorem batch7 : (batch 7).all rowOK = true := by decide +kernel

private theorem batchOK (i : Nat) (hi : i < 8) : (batch i).all rowOK = true := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7

private theorem rowCheck {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 238) : rowOK n = true := by
  let i := (n - 1) / 30
  have hi : i < 8 := by dsimp [i]; omega
  apply List.all_eq_true.mp (batchOK i hi)
  apply List.mem_range'.mpr
  refine ⟨(n - 1) % 30, ?_, ?_⟩
  · dsimp [i]
    omega
  · dsimp [batch, i]
    omega

theorem master_length : 240 ≤ master.length := by decide +kernel

private theorem evenMaster_length : 238 ≤ evenMaster.length := by decide +kernel

private theorem oddAbundantLowerCheck : (List.range 945).all oddAllowed = true := by decide +kernel

private theorem odd_abundant_ge {x : Nat} (ha : Abundant x) (ho : x % 2 = 1) : 945 ≤ x := by
  by_cases h : x < 945
  · have hc := List.all_eq_true.mp oddAbundantLowerCheck x (List.mem_range.mpr h)
    simp [oddAllowed, ho, isAbundant_eq_true.mpr ha] at hc
  · omega

private theorem odd_member_of_odd_sum {xs : List Nat} (h : xs.sum % 2 = 1) :
    ∃ x ∈ xs, x % 2 = 1 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x % 2 = 1
    · exact ⟨x, List.mem_cons_self, hx⟩
    · have h0 : x % 2 = 0 := by omega
      have ht : xs.sum % 2 = 1 := by
        rw [List.sum_cons, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod] at h
        exact h
      obtain ⟨y, hy, hyOdd⟩ := ih ht
      exact ⟨y, List.mem_cons_of_mem x hy, hyOdd⟩

/-- Every odd abundant sum of between one and 238 distinct abundant numbers
admits a smaller abundant sum with the same number of summands. -/
theorem smaller_witness_below_239 {ys : List Nat}
    (hy : ys.Pairwise (· < ·)) (hys : ∀ z ∈ ys, Abundant z)
    (hn : 1 ≤ ys.length) (hn' : ys.length ≤ 238)
    (ha : Abundant ys.sum) (ho : ys.sum % 2 = 1) :
    ∃ zs : List Nat, zs.Pairwise (· < ·) ∧ (∀ z ∈ zs, Abundant z) ∧
      zs.length = ys.length ∧ Abundant zs.sum ∧ zs.sum < ys.sum := by
  let n := ys.length
  have hc := rowCheck hn hn'
  unfold rowOK at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hextra, hab⟩, horder⟩, hbound⟩ := hc
  refine ⟨evenWitness n, ?_, ?_, ?_, isAbundant_eq_true.mp hab, ?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨evenMaster_sorted.take, by simp, ?_⟩
    intro x hx y hy
    have hxy := (List.all_eq_true.mp horder) x hx
    simp only [List.mem_singleton] at hy
    subst y
    exact of_decide_eq_true hxy
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact (evenMaster_all z (List.mem_of_mem_take h)).1
    · simp only [List.mem_singleton] at h
      subst z
      exact isAbundant_eq_true.mp hextra
  · have hh : n - 1 ≤ evenMaster.length := by have := evenMaster_length; omega
    simp only [evenWitness, evenPrefix, List.length_append, List.length_take,
      List.length_cons, List.length_nil, Nat.min_eq_left hh]
    dsimp [n] at *
    omega
  · by_cases h : n ≤ 230
    · rw [if_pos h] at hbound
      obtain ⟨x, hx, hxodd⟩ := odd_member_of_odd_sum ho
      have hmin := member_plus_prefix_le master ys master_sorted hy hys master_cover hx
      have h945 := odd_abundant_ge (hys x hx) hxodd
      have he := of_decide_eq_true hbound
      dsimp [n] at *
      omega
    · rw [if_neg h] at hbound
      by_cases hlt : (evenWitness n).sum < ys.sum
      · exact hlt
      exfalso
      have hh : ys.length ≤ master.length := by have := master_length; omega
      have hmin := prefix_sum_lower master ys master_sorted hy hys master_cover hh
      let lo := (master.take n).sum
      have hmember : ys.sum ∈ lateRange n := by
        change ys.sum ∈ List.range' lo ((evenWitness n).sum + 1 - lo)
        apply List.mem_range'.mpr
        refine ⟨ys.sum - lo, ?_, ?_⟩
        · change lo ≤ ys.sum at hmin
          omega
        · change lo ≤ ys.sum at hmin
          omega
      have hbad := List.all_eq_true.mp hbound ys.sum hmember
      simp [oddAllowed, ho, isAbundant_eq_true.mpr ha] at hbad

theorem prefix240_sum : (master.take 240).sum = 119921 := by decide +kernel

/-- A sum with at least 240 distinct abundant summands exceeds the witness. -/
theorem sum_ge_of_240 {ys : List Nat}
    (hy : ys.Pairwise (· < ·)) (hys : ∀ z ∈ ys, Abundant z)
    (hn : 240 ≤ ys.length) : 119921 ≤ ys.sum := by
  have hlen : (ys.take 240).length = 240 := by simp [List.length_take, hn]
  have hh : (ys.take 240).length ≤ master.length := by rw [hlen]; exact master_length
  have hl := prefix_sum_lower master (ys.take 240) master_sorted hy.take
    (fun z hz => hys z (List.mem_of_mem_take hz)) master_cover hh
  rw [hlen, prefix240_sum] at hl
  have htotal : ys.sum = (ys.take 240).sum + (ys.drop 240).sum := by
    rw [←List.sum_append, List.take_append_drop]
  omega

def witness239 : List Nat := master.take 237 ++ [972, 990]

theorem witness239_sorted : witness239.Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨master_sorted.take, by decide, ?_⟩
  have hall : (master.take 237).all (fun n => n < 972) = true := by decide +kernel
  intro x hx y hy
  have hx' : x < 972 := of_decide_eq_true (List.all_eq_true.mp hall x hx)
  simp at hy
  omega

theorem witness239_all : ∀ z ∈ witness239, Abundant z := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact master_all z (List.mem_of_mem_take h)
  · simp at h
    rcases h with rfl | rfl <;> decide +kernel

theorem witness239_length : witness239.length = 239 := by decide +kernel

theorem witness239_sum : witness239.sum = 118965 := by decide +kernel

theorem witness239_abundant : Abundant witness239.sum := by decide +kernel

end FrontierMath.A401272
