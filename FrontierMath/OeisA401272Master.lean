import FrontierMath.OeisA401272Abundance
import Init.Data.List.Nat.Pairwise
import Lean.Elab.Tactic.Omega

/-! # Finite ordered lists of abundant numbers -/

namespace FrontierMath.A401272

def master : List Nat := [
  12, 18, 20, 24, 30, 36, 40, 42, 48, 54, 56, 60, 66, 70, 72, 78,
  80, 84, 88, 90, 96, 100, 102, 104, 108, 112, 114, 120, 126, 132, 138, 140,
  144, 150, 156, 160, 162, 168, 174, 176, 180, 186, 192, 196, 198, 200, 204, 208,
  210, 216, 220, 222, 224, 228, 234, 240, 246, 252, 258, 260, 264, 270, 272, 276,
  280, 282, 288, 294, 300, 304, 306, 308, 312, 318, 320, 324, 330, 336, 340, 342,
  348, 350, 352, 354, 360, 364, 366, 368, 372, 378, 380, 384, 390, 392, 396, 400,
  402, 408, 414, 416, 420, 426, 432, 438, 440, 444, 448, 450, 456, 460, 462, 464,
  468, 474, 476, 480, 486, 490, 492, 498, 500, 504, 510, 516, 520, 522, 528, 532,
  534, 540, 544, 546, 550, 552, 558, 560, 564, 570, 572, 576, 580, 582, 588, 594,
  600, 606, 608, 612, 616, 618, 620, 624, 630, 636, 640, 642, 644, 648, 650, 654,
  660, 666, 672, 678, 680, 684, 690, 696, 700, 702, 704, 708, 714, 720, 726, 728,
  732, 736, 738, 740, 744, 748, 750, 756, 760, 762, 768, 770, 774, 780, 784, 786,
  792, 798, 800, 804, 810, 812, 816, 820, 822, 828, 832, 834, 836, 840, 846, 852,
  858, 860, 864, 868, 870, 876, 880, 882, 888, 894, 896, 900, 906, 910, 912, 918,
  920, 924, 928, 930, 936, 940, 942, 945, 948, 952, 954, 960, 966, 968, 972, 978,
  980, 984, 990, 992, 996, 1000, 1002, 1008, 1014, 1020, 1026, 1032, 1036, 1038, 1040, 1044,
  1050, 1056, 1060, 1062, 1064, 1068, 1074, 1080, 1086, 1088, 1092, 1098, 1100
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem master_eq_filter : master = (List.range 1101).filter isAbundant := by decide +kernel

def evenMaster : List Nat :=
  master.filter (fun x => x % 2 == 0)

theorem mem_master {z : Nat} : z ∈ master ↔ z < 1101 ∧ Abundant z := by
  simp only [master_eq_filter, List.mem_filter, List.mem_range, isAbundant_eq_true]

theorem mem_evenMaster {z : Nat} :
    z ∈ evenMaster ↔ z < 1101 ∧ Abundant z ∧ z % 2 = 0 := by
  simp [evenMaster, mem_master, and_assoc]

theorem master_sorted : master.Pairwise (· < ·) := by
  rw [master_eq_filter]
  exact List.pairwise_lt_range.filter _

theorem evenMaster_sorted : evenMaster.Pairwise (· < ·) :=
  master_sorted.filter _

theorem master_all : ∀ z ∈ master, Abundant z :=
  fun _ hz => (mem_master.mp hz).2

theorem evenMaster_all : ∀ z ∈ evenMaster, Abundant z ∧ z % 2 = 0 :=
  fun _ hz => (mem_evenMaster.mp hz).2

theorem master_cover : ∀ z, Abundant z → z ∈ master ∨ ∀ w ∈ master, w ≤ z := by
  intro z hz
  by_cases h : z < 1101
  · exact Or.inl (mem_master.mpr ⟨h, hz⟩)
  · exact Or.inr (fun _ hw => by have := (mem_master.mp hw).1; omega)

theorem evenMaster_cover :
    ∀ z, (Abundant z ∧ z % 2 = 0) → z ∈ evenMaster ∨ ∀ w ∈ evenMaster, w ≤ z := by
  intro z hz
  by_cases h : z < 1101
  · exact Or.inl (mem_evenMaster.mpr ⟨h, hz⟩)
  · exact Or.inr (fun _ hw => by have := (mem_evenMaster.mp hw).1; omega)

end FrontierMath.A401272
