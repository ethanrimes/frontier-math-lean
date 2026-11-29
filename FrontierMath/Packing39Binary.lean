import FrontierMath.Packing39Exact
import Mathlib.InformationTheory.Hamming

namespace FrontierMath

private def ones {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i = true)

private def supportEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := ones
  invFun := fun s i => decide (i ∈ s)
  left_inv v := by funext i; simp [ones]
  right_inv s := by ext i; simp [ones]

/-- The usual binary constant-weight, minimum-Hamming-distance condition. -/
def IsBinaryCode {n : ℕ} (words : Finset (Fin n → Bool)) (w d : ℕ) : Prop :=
  (∀ v ∈ words, (Finset.univ.filter (fun i => v i = true)).card = w) ∧
  (∀ u ∈ words, ∀ v ∈ words, u ≠ v → d ≤ hammingDist u v)

private lemma distance_count {n : ℕ} (u v : Fin n → Bool) :
    hammingDist u v + 2*(ones u ∩ ones v).card = (ones u).card + (ones v).card := by
  have hd : Finset.univ.filter (fun i => u i ≠ v i) =
      (ones u ∪ ones v) \ (ones u ∩ ones v) := by
    ext i
    cases hu : u i <;> cases hv : v i <;> simp [ones,hu,hv]
  have hsub : ones u ∩ ones v ⊆ ones u ∪ ones v := by
    intro a ha
    exact Finset.mem_union_left _ (Finset.mem_inter.mp ha).1
  have h₁ := Finset.card_sdiff_add_card_eq_card hsub
  have h₂ := Finset.card_union_add_card_inter (ones u) (ones v)
  rw [hammingDist,hd]
  omega

private lemma binary_iff_packing {n : ℕ} (words : Finset (Fin n → Bool)) :
    IsBinaryCode words 5 8 ↔ IsPacking n (words.map (supportEquiv n).toEmbedding) := by
  classical
  constructor
  · rintro ⟨wt,dist⟩
    constructor
    · intro b hb
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
      exact wt v hv
    · intro a ha b hb hd
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
      have hd' := dist u hu v hv (fun h => hd (h ▸ rfl))
      have h := distance_count u v
      have wu : (ones u).card=5 := wt u hu
      have wv : (ones v).card=5 := wt v hv
      change (ones u ∩ ones v).card ≤ 1
      omega
  · rintro ⟨size,inter⟩
    have wt (v : Fin n → Bool) (hv : v ∈ words) : (ones v).card = 5 :=
      size _ (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
    refine ⟨wt,?_⟩
    intro u hu v hv hne
    have hi : (ones u ∩ ones v).card ≤ 1 :=
      inter _ (Finset.mem_map.mpr ⟨u,hu,rfl⟩) _ (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
        (fun h => hne ((supportEquiv n).injective h))
    have h := distance_count u v
    rw [wt u hu,wt v hv] at h
    omega

/-- A(39,8,5)=70 in a formulation directly quantifying over binary words and
mathlib's Hamming distance. -/
theorem binaryCode39_exact :
    IsGreatest {m : ℕ | ∃ C : Finset (Fin 39 → Bool), IsBinaryCode C 5 8 ∧ C.card = m} 70 := by
  classical
  let e := supportEquiv 39
  let C := packing39Witness.map e.symm.toEmbedding
  have he : C.map e.toEmbedding = packing39Witness := by
    ext b
    simp [C,e]
  refine ⟨⟨C,(binary_iff_packing C).2 (he ▸ packing39Witness_valid.1),?_⟩,?_⟩
  · simpa [C] using packing39Witness_valid.2
  · rintro m ⟨words,h,rfl⟩
    simpa using packing39_upper ((binary_iff_packing words).1 h)

end FrontierMath
