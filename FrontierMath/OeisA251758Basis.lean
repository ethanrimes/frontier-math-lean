import FrontierMath.OeisA251758Sort
import FrontierMath.OeisA251758Defs

namespace FrontierMath.A251758


private theorem gap_has_factor :
    ∀ i : Fin 7, ∀ p : Fin 38,
      primeBasis[i.val]! < p.val → p.val < primeBasis[i.val + 1]! →
      ∃ d : Fin 38, d.val ∣ p.val ∧ d.val ≠ 1 ∧ d.val ≠ p.val := by
  decide

/-- Each ordered distinct prime greater than seven is at least the corresponding basis prime. -/
theorem primeBasis_get_le (ps : List Nat) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, 11 ≤ p ∧ (∀ d, d ∣ p → d = 1 ∨ d = p))
    (i : Nat) (hi : i < ps.length) (hi8 : i < primeBasis.length) :
    primeBasis[i] ≤ ps[i] := by
  induction i with
  | zero => exact (hp _ (List.getElem_mem hi)).1
  | succ i ih =>
    have hi7 : i < 7 := by simp [primeBasis] at hi8; omega
    have hib : i < primeBasis.length := by simp [primeBasis]; omega
    have hip : i < ps.length := by omega
    have before := ih hip hib
    have rising := List.pairwise_iff_getElem.mp hs i (i + 1) hip hi (by omega)
    apply Nat.le_of_not_gt
    intro hlt
    have h37 : primeBasis[i + 1] ≤ 37 := by
      have upper : ∀ p ∈ primeBasis, p ≤ 37 := by simp [primeBasis]
      exact upper _ (List.getElem_mem hi8)
    let p : Fin 38 := ⟨ps[i + 1], by omega⟩
    have hlo : primeBasis[(⟨i, hi7⟩ : Fin 7).val]! < p.val := by
      change primeBasis[i]! < ps[i + 1]
      rw [getElem!_pos primeBasis i hib]
      omega
    have hup : p.val < primeBasis[(⟨i, hi7⟩ : Fin 7).val + 1]! := by
      change ps[i + 1] < primeBasis[i + 1]!
      rwa [getElem!_pos primeBasis (i + 1) hi8]
    obtain ⟨d, hd, hd1, hdp⟩ := gap_has_factor ⟨i, hi7⟩ p hlo hup
    exact (hp _ (List.getElem_mem hi)).2 d.val hd |>.elim hd1 hdp

theorem AlignedLE.prod_le {xs ys : List Nat} (h : AlignedLE xs ys) :
    xs.prod ≤ ys.prod := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hxy _ ih => exact Nat.mul_le_mul hxy ih

private theorem one_le_prod {xs : List Nat} (hp : ∀ x ∈ xs, 1 ≤ x) :
    1 ≤ xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.prod_cons]
    exact Nat.mul_le_mul (hp _ (by simp)) (ih (fun y hy ↦ hp y (by simp [hy])))

theorem num_primes_lt_eight (ps : List Nat) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, 11 ≤ p ∧ (∀ d, d ∣ p → d = 1 ∨ d = p))
    (n : Nat) (hprod : ps.prod ≤ n) (hn : n < 35336848261) :
    ps.length < 8 := by
  apply Nat.lt_of_not_ge
  intro hlen
  have ht : primeBasis.length = (ps.take 8).length := by
    simp [List.length_take, primeBasis, Nat.min_eq_left hlen]
  have hpref : AlignedLE primeBasis (ps.take 8) :=
    AlignedLE.of_get ht fun i hi htake ↦ by
      rw [List.getElem_take]
      have hips : i < ps.length := by rw [List.length_take] at htake; omega
      exact primeBasis_get_le ps hs hp i hips hi
  have hsmall : (ps.take 8).prod ≤ ps.prod := by
    have hpos : 1 ≤ (ps.drop 8).prod := one_le_prod fun x hx ↦
      Nat.le_trans (by decide) (hp x (List.mem_of_mem_drop hx)).1
    have h := Nat.mul_le_mul (Nat.le_refl (ps.take 8).prod) hpos
    rw [← List.prod_append, List.take_append_drop] at h
    simpa using h
  have hprod' := hpref.prod_le
  have hb : primeBasis.prod = 35336848261 := by decide
  omega

theorem exponent_le_ten (n p e : Nat) (hp : 11 ≤ p) (he : p ^ e ≤ n)
    (hn : n < 35336848261) : e ≤ 10 := by
  apply Nat.le_of_not_gt
  intro h
  have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 11) (by omega : 11 ≤ e))
    (Nat.pow_le_pow_left hp e)
  have hb : 35336848261 ≤ 11 ^ 11 := by decide
  omega

end FrontierMath.A251758
