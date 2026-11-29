import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

namespace FrontierMath

open Finset

/-- Five-element subsets of an n-point space, with each pair of points used at most once.
The incidence vectors of distinct blocks have Hamming distance at least eight. -/
def IsPacking (n : ℕ) (blocks : Finset (Finset (Fin n))) : Prop :=
  (∀ b ∈ blocks, b.card = 5) ∧
  (∀ a ∈ blocks, ∀ b ∈ blocks, a ≠ b → (a ∩ b).card ≤ 1)

instance (n : ℕ) (blocks : Finset (Finset (Fin n))) : Decidable (IsPacking n blocks) := by
  unfold IsPacking
  infer_instance

private def through {n : ℕ} (blocks : Finset (Finset (Fin n))) (p : Fin n) :=
  blocks.filter (p ∈ ·)

private theorem point_degree_bound {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (h : IsPacking n blocks) (p : Fin n) :
    (through blocks p).card ≤ (n - 1) / 4 := by
  have disjoint_erase : (↑(through blocks p) : Set (Finset (Fin n))).PairwiseDisjoint
      (fun b ↦ b.erase p) := by
    intro a ha b hb hne
    change Disjoint (a.erase p) (b.erase p)
    rw [Finset.disjoint_left]
    intro x hx hy
    change a ∈ through blocks p at ha
    change b ∈ through blocks p at hb
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hx' := Finset.mem_erase.mp hx
    have hy' := Finset.mem_erase.mp hy
    exact hx'.1 (Finset.card_le_one.mp (h.2 a ha'.1 b hb'.1 hne)
      x (Finset.mem_inter.mpr ⟨hx'.2, hy'.2⟩) p (Finset.mem_inter.mpr ⟨ha'.2, hb'.2⟩))
  have subset_erase : (through blocks p).biUnion (fun b ↦ b.erase p) ⊆ univ.erase p := by
    intro x hx
    obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxb).1, Finset.mem_univ x⟩
  have size := card_le_card subset_erase
  rw [card_biUnion disjoint_erase, card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin] at size
  have sum_erase : ∑ b ∈ through blocks p, (b.erase p).card = (through blocks p).card * 4 := by
    calc
      _ = ∑ _b ∈ through blocks p, 4 := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨hb', hp⟩ := Finset.mem_filter.mp hb
        rw [card_erase_of_mem hp, h.1 b hb']
      _ = _ := by simp
  rw [sum_erase] at size
  omega

/-- Count incidences at all points to obtain the first Johnson bound in weight five. -/
theorem packing_upper_bound {n : ℕ} {blocks : Finset (Finset (Fin n))}
    (h : IsPacking n blocks) : blocks.card * 5 ≤ n * ((n - 1) / 4) := by
  classical
  calc
    blocks.card * 5 = ∑ b ∈ blocks, b.card := by
      calc
        _ = ∑ _b ∈ blocks, 5 := by simp
        _ = _ := Finset.sum_congr rfl fun b hb ↦ (h.1 b hb).symm
    _ = ∑ b ∈ blocks, ∑ p : Fin n, if p ∈ b then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.sum_filter]
      simp
    _ = ∑ p : Fin n, (through blocks p).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      simp [through]
    _ ≤ ∑ _p : Fin n, (n - 1) / 4 :=
      Finset.sum_le_sum fun p _ ↦ point_degree_bound h p
    _ = _ := by simp [Nat.nsmul_eq_mul]

theorem packing27_upper {blocks : Finset (Finset (Fin 27))}
    (h : IsPacking 27 blocks) : blocks.card ≤ 32 := by
  have := packing_upper_bound h
  omega

theorem packing30_upper {blocks : Finset (Finset (Fin 30))}
    (h : IsPacking 30 blocks) : blocks.card ≤ 42 := by
  have := packing_upper_bound h
  omega

theorem packing39_upper {blocks : Finset (Finset (Fin 39))}
    (h : IsPacking 39 blocks) : blocks.card ≤ 70 := by
  have := packing_upper_bound h
  omega

end FrontierMath
