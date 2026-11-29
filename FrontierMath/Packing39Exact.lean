import FrontierMath.Packing

namespace FrontierMath

/-- A 70-block packing obtained by developing twenty blocks under an order-three
permutation fixing points 0 through 8, with ten additional fixed blocks. -/
def packing39Witness : Finset (Finset (Fin 39)) :=
  {{0, 2, 4, 6, 8},
   {1, 3, 5, 7, 8},
   {0, 1, 9, 10, 11},
   {1, 2, 12, 13, 14},
   {2, 3, 15, 16, 17},
   {3, 4, 18, 19, 20},
   {4, 5, 21, 22, 23},
   {5, 6, 24, 25, 26},
   {6, 7, 27, 28, 29},
   {0, 7, 30, 31, 32},
   {0, 12, 24, 27, 33},
   {0, 13, 25, 28, 34},
   {0, 14, 26, 29, 35},
   {0, 15, 18, 21, 36},
   {0, 16, 19, 22, 37},
   {0, 17, 20, 23, 38},
   {1, 15, 22, 24, 30},
   {1, 16, 23, 25, 31},
   {1, 17, 21, 26, 32},
   {1, 18, 28, 33, 37},
   {1, 19, 29, 34, 38},
   {1, 20, 27, 35, 36},
   {2, 9, 18, 26, 27},
   {2, 10, 19, 24, 28},
   {2, 11, 20, 25, 29},
   {2, 21, 30, 35, 37},
   {2, 22, 31, 33, 38},
   {2, 23, 32, 34, 36},
   {3, 9, 24, 35, 38},
   {3, 10, 25, 33, 36},
   {3, 11, 26, 34, 37},
   {3, 12, 21, 28, 31},
   {3, 13, 22, 29, 32},
   {3, 14, 23, 27, 30},
   {4, 9, 12, 30, 34},
   {4, 10, 13, 31, 35},
   {4, 11, 14, 32, 33},
   {4, 15, 26, 28, 38},
   {4, 16, 24, 29, 36},
   {4, 17, 25, 27, 37},
   {5, 9, 29, 31, 37},
   {5, 10, 27, 32, 38},
   {5, 11, 28, 30, 36},
   {5, 12, 17, 19, 35},
   {5, 13, 15, 20, 33},
   {5, 14, 16, 18, 34},
   {6, 9, 16, 21, 33},
   {6, 10, 17, 22, 34},
   {6, 11, 15, 23, 35},
   {6, 12, 20, 32, 37},
   {6, 13, 18, 30, 38},
   {6, 14, 19, 31, 36},
   {7, 9, 13, 17, 36},
   {7, 10, 14, 15, 37},
   {7, 11, 12, 16, 38},
   {7, 18, 22, 25, 35},
   {7, 19, 23, 26, 33},
   {7, 20, 21, 24, 34},
   {8, 12, 22, 26, 36},
   {8, 13, 23, 24, 37},
   {8, 14, 21, 25, 38},
   {8, 15, 27, 31, 34},
   {8, 16, 28, 32, 35},
   {8, 17, 29, 30, 33},
   {9, 14, 20, 22, 28},
   {10, 12, 18, 23, 29},
   {11, 13, 19, 21, 27},
   {9, 15, 19, 25, 32},
   {10, 16, 20, 26, 30},
   {11, 17, 18, 24, 31}}

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
/-- The displayed blocks satisfy the pair condition and attain the upper bound. -/
theorem packing39Witness_valid :
    IsPacking 39 packing39Witness ∧ packing39Witness.card = 70 := by
  decide +kernel

/-- The maximum size of a weight-five binary code on 39 coordinates
with minimum distance eight is 70. -/
theorem packing39_exact :
    (∃ blocks : Finset (Finset (Fin 39)), IsPacking 39 blocks ∧ blocks.card = 70) ∧
    (∀ blocks : Finset (Finset (Fin 39)), IsPacking 39 blocks → blocks.card ≤ 70) := by
  exact ⟨⟨packing39Witness, packing39Witness_valid⟩, fun _ => packing39_upper⟩

end FrontierMath
