import FrontierMath.OeisA395562Rank
import Mathlib.Data.Nat.Nth

namespace FrontierMath.OeisA395562

open Finset

/-- A001597 at its one-based OEIS index. Only positive indices are used. -/
noncomputable def perfectPowerAt (n : ℕ) := Nat.nth PerfectPower (n-1)

/-- A395562 at its one-based OEIS index. -/
noncomputable def sequence (n : ℕ) := rootSum (perfectPowerAt n)

theorem infinite_powers : (Set.ofPred PerfectPower).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨(a+1)^2,⟨a+1,by omega,2,by decide,rfl⟩,?_⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem perfectPowerAt_mem (n : ℕ) : PerfectPower (perfectPowerAt n) :=
  Nat.nth_mem_of_infinite infinite_powers _

private theorem rank_eq_count (x : ℕ) [DecidablePred PerfectPower] :
    rank x = Nat.count PerfectPower (x+1) := by
  classical
  rw [rank,Nat.count_eq_card_filter_range]
  congr 1
  ext y
  simp only [mem_filter,mem_Icc,mem_range]
  constructor
  · rintro ⟨⟨_,hy⟩,hp⟩; exact ⟨by omega,hp⟩
  · rintro ⟨hy,hp⟩
    obtain ⟨b,hb,k,hk,h⟩ := hp
    have := Nat.pow_pos hb (n := k)
    exact ⟨⟨by omega,by omega⟩,b,hb,k,hk,h⟩

theorem rank_perfectPowerAt {n : ℕ} (hn : 0 < n) : rank (perfectPowerAt n) = n := by
  classical
  rw [rank_eq_count, perfectPowerAt,Nat.count_nth_succ_of_infinite infinite_powers]
  omega

theorem perfectPowerAt_rank {x : ℕ} (hx : PerfectPower x) : perfectPowerAt (rank x) = x := by
  classical
  rw [perfectPowerAt,rank_eq_count,Nat.count_succ,if_pos hx,Nat.add_sub_cancel,Nat.nth_count hx]

theorem rank_one : rank 1 = 1 := by
  have h := rank_eq_moebius (x := 1) (cap := 0) (by decide) (by decide)
  simpa using h

theorem rank_four : rank 4 = 2 := by
  have h := rank_eq_moebius (x := 4) (cap := 2) (by decide) (by decide)
  have ev : 1 - ∑ k ∈ Icc 2 2, ArithmeticFunction.moebius k * ((Nat.nthRoot k 4 : ℤ)-1) = 2 := by decide +kernel
  omega

theorem rank_eightyone : rank 81 = 12 := by
  have h := rank_eq_moebius (x := 81) (cap := 6) (by decide) (by decide)
  have ev : 1 - ∑ k ∈ Icc 2 6, ArithmeticFunction.moebius k * ((Nat.nthRoot k 81 : ℤ)-1) = 12 := by decide +kernel
  omega

theorem rootSum_one : rootSum 1 = 1 := by
  classical
  have hr : IsRoot 1 1 := ⟨by decide,2,by decide,by decide⟩
  simp [rootSum,Finset.sum_filter,hr]

/-- A classification by the perfect power itself gives the fixed indices of A395562. -/
theorem fixed_indices_of_values
    (h : ∀ x, PerfectPower x → (rank x = rootSum x ↔ x=1 ∨ x=4 ∨ x=81))
    (n : ℕ) (hn : 0 < n) :
    sequence n = n ↔ n=1 ∨ n=2 ∨ n=12 := by
  have hp := perfectPowerAt_mem n
  have he := rank_perfectPowerAt hn
  constructor
  · intro hf
    have hs : rank (perfectPowerAt n) = rootSum (perfectPowerAt n) := he.trans hf.symm
    rcases (h _ hp).1 hs with h1|h4|h81
    · left; rw [← he,h1,rank_one]
    · right; left; rw [← he,h4,rank_four]
    · right; right; rw [← he,h81,rank_eightyone]
  · intro hn'
    have r (x : ℕ) (hx : PerfectPower x) (hv : x=1 ∨ x=4 ∨ x=81) (idx : rank x = n) :
        sequence n = n := by
      rw [← idx,sequence,perfectPowerAt_rank hx]
      exact ((h x hx).2 hv).symm
    rcases hn' with rfl|rfl|rfl
    · exact r 1 ⟨1,by decide,2,by decide,by decide⟩ (.inl rfl) rank_one
    · exact r 4 ⟨2,by decide,2,by decide,by decide⟩ (.inr (.inl rfl)) rank_four
    · exact r 81 ⟨3,by decide,4,by decide,by decide⟩ (.inr (.inr rfl)) rank_eightyone

end FrontierMath.OeisA395562
