import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import FrontierMath.OeisA401730Certificate

namespace FrontierMath.OeisA401730

open Finset Certificate

/-- Product of the primes strictly below p. -/
def primorialBelow (p : ℕ) : ℕ := ∏ q ∈ (range p).filter Nat.Prime, q

/-- The common denominator of the reciprocal prime sum before reduction. -/
def radical (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

/-- Numerator obtained by writing every reciprocal over the common denominator. -/
def unreducedNum (s : Finset ℕ) (e : ℕ → ℕ) : ℕ :=
  ∑ p ∈ s, e p * radical (s.erase p)

/-- Fully additive comparison function. -/
def additive (s : Finset ℕ) (e : ℕ → ℕ) : ℕ := ∑ p ∈ s, e p * primorialBelow p

/-- The reciprocal prime sum in the OEIS definition. -/
def reciprocalSum (n : ℕ) : ℚ := ∑ p ∈ n.primeFactors, (n.factorization p : ℚ) / p

/-- The condition that no prime p occurs with exponent at least p. -/
def Admissible (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, n.factorization p < p

/-- A401730 membership for positive integers. -/
def InA401730 (n : ℕ) : Prop :=
  0 < n ∧ Admissible n ∧ (additive n.primeFactors n.factorization : ℤ) ∣ (reciprocalSum n).num

/-- A401732 membership for positive integers. -/
def InA401732 (n : ℕ) : Prop :=
  0 < n ∧ Admissible n ∧ (reciprocalSum n).num = additive n.primeFactors n.factorization

private lemma exponent_pos {n p : ℕ} (h : p ∈ n.primeFactors) : 0 < n.factorization p := by
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using h))

theorem admissible_iff {n : ℕ} (hn : n ≠ 0) :
    Admissible n ↔ ∀ p, Nat.Prime p → ¬ p ^ p ∣ n := by
  constructor
  · intro h p hp hdiv
    have hle := (hp.pow_dvd_iff_le_factorization hn).mp hdiv
    have hp' : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact (hp.pos.trans_le hle).ne'
    exact (not_le_of_gt (h p hp')) hle
  · intro h p hp
    have hPrime := Nat.prime_of_mem_primeFactors hp
    exact lt_of_not_ge fun hle =>
      h p hPrime ((hPrime.pow_dvd_iff_le_factorization hn).mpr hle)

private lemma radical_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < radical s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radical]
  | @insert p s hp ih =>
    rw [radical, prod_insert hp]
    exact Nat.mul_pos (hs p (mem_insert_self p s)).pos
      (ih fun q hq => hs q (mem_insert_of_mem hq))

private lemma prime_dvd_radical_iff {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hs : ∀ q ∈ s, Nat.Prime q) : p ∣ radical s ↔ p ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radical, hp.ne_one]
  | @insert q s hq ih =>
    have hqp := hs q (mem_insert_self q s)
    have hsp : ∀ r ∈ s, Nat.Prime r := fun r hr => hs r (mem_insert_of_mem hr)
    rw [radical, prod_insert hq, hp.dvd_mul]
    change (p ∣ q ∨ p ∣ radical s) ↔ p ∈ insert q s
    rw [ih hsp, mem_insert]
    exact or_congr (Nat.prime_dvd_prime_iff_eq hp hqp) Iff.rfl

private lemma coprime_num_radical {n : ℕ} (hn : Admissible n) :
    Nat.Coprime (unreducedNum n.primeFactors n.factorization) (radical n.primeFactors) := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  have hpd := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have hpn : p ∈ n.primeFactors :=
    (prime_dvd_radical_iff hp fun _ => Nat.prime_of_mem_primeFactors).mp hpd
  have hnu : p ∣ unreducedNum n.primeFactors n.factorization :=
    dvd_trans hd (Nat.gcd_dvd_left _ _)
  rw [unreducedNum, ← Finset.sum_erase_add _ _ hpn] at hnu
  have hrest : p ∣ ∑ q ∈ n.primeFactors.erase p,
      n.factorization q * radical (n.primeFactors.erase q) := by
    apply Finset.dvd_sum
    intro q hq
    have hpq : p ∈ n.primeFactors.erase q :=
      mem_erase.mpr ⟨(mem_erase.mp hq).1.symm, hpn⟩
    exact dvd_mul_of_dvd_right
      ((prime_dvd_radical_iff hp fun _ hr => Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr)).mpr hpq) _
  have hprod := (Nat.dvd_add_iff_right hrest).mpr hnu
  rcases hp.dvd_mul.mp hprod with hExp | hRad
  · exact (not_le_of_gt (hn p hpn)) (Nat.le_of_dvd (exponent_pos hpn) hExp)
  · exact (notMem_erase p n.primeFactors)
      ((prime_dvd_radical_iff hp fun _ hr => Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr)).mp hRad)

theorem reciprocalSum_num {n : ℕ} (hn : Admissible n) :
    (reciprocalSum n).num = unreducedNum n.primeFactors n.factorization := by
  let s := n.primeFactors
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ => Nat.prime_of_mem_primeFactors
  have hr := radical_pos hs
  have heq : reciprocalSum n =
      ((unreducedNum s n.factorization : ℕ) : ℚ) / (radical s : ℚ) := by
    unfold reciprocalSum unreducedNum
    push_cast
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast (hs p hp).ne_zero
    have hr' : (radical s : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
    have hpm : p * radical (s.erase p) = radical s :=
      Finset.mul_prod_erase s id hp
    have hpm' : (p : ℚ) * (radical (s.erase p) : ℚ) = (radical s : ℚ) := by exact_mod_cast hpm
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    apply (div_eq_div_iff hp' hr').2
    rw [← hpm']
    ac_rfl
  rw [heq]
  have hc := coprime_num_radical hn
  exact Rat.num_div_eq_of_coprime (a := (unreducedNum s n.factorization : ℤ))
    (b := (radical s : ℤ)) (by exact_mod_cast hr) (by simpa using hc)


private lemma numerator_le {n : ℕ} (hn : 0 < n) (hle : n ≤ bound) :
    unreducedNum n.primeFactors n.factorization ≤ 45 * n := by
  have hp := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hpow (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ p ^ n.factorization p := by
    simpa using Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
      (exponent_pos hp : 1 ≤ n.factorization p)
  have hcard : n.primeFactors.card ≤ 45 := by
    have h : 2 ^ n.primeFactors.card ≤ n := by
      calc
        2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_le_prod' fun p h => (Nat.prime_of_mem_primeFactors h).two_le.trans (hpow p h)
        _ = n := hp
    by_contra! hlt
    have hh : 2 ^ 46 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) hlt
    have hbig := hh.trans (h.trans hle)
    exact (by decide : ¬ 2 ^ 46 ≤ bound) hbig
  calc
    unreducedNum n.primeFactors n.factorization ≤ ∑ _p ∈ n.primeFactors, n := by
      apply Finset.sum_le_sum
      intro p hpn
      have hp2 := (Nat.prime_of_mem_primeFactors hpn).two_le
      have he : n.factorization p ≤ p ^ n.factorization p :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp2 _)
      calc
        n.factorization p * radical (n.primeFactors.erase p) ≤
            p ^ n.factorization p * (∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q) :=
          Nat.mul_le_mul he (Finset.prod_le_prod' fun q hq => hpow q (mem_of_mem_erase hq))
        _ = n := (Finset.mul_prod_erase _ _ hpn).trans hp
    _ ≤ 45 * n := by simpa using Nat.mul_le_mul_right n hcard

private lemma primorialBelow_mono : Monotone primorialBelow := by
  intro p q hpq
  unfold primorialBelow
  exact Finset.prod_le_prod_of_subset_of_one_le'
    (fun j hj => mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hj).1).trans_le hpq),
      (mem_filter.mp hj).2⟩)
    (fun j hj _ => (mem_filter.mp hj).2.pos)

private lemma no_large_primes {n : ℕ} (hn : 0 < n) (hle : n ≤ bound)
    (hd : additive n.primeFactors n.factorization ∣ unreducedNum n.primeFactors n.factorization)
    (hpos : 0 < unreducedNum n.primeFactors n.factorization) :
    ∀ p ∈ n.primeFactors, p < 47 := by
  intro p hp
  by_contra! h
  have h47 : primorialBelow 47 = 13082761331670030 := by decide +kernel
  have hlo := primorialBelow_mono h
  rw [h47] at hlo
  have h1 := Nat.le_mul_of_pos_left (m := primorialBelow p) (exponent_pos hp)
  have h2 : n.factorization p * primorialBelow p ≤ additive n.primeFactors n.factorization :=
    Finset.single_le_sum
      (f := fun q => n.factorization q * primorialBelow q) (fun _ _ => Nat.zero_le _) hp
  have hu := Nat.le_of_dvd hpos hd
  have hm := numerator_le hn hle
  unfold bound at hle
  omega

private def weights (l : List ℕ) : List (ℕ × ℕ) := l.map fun p => (p, primorialBelow p)

private lemma weights_primeList : weights primeList = primeWeights := by
  decide +kernel

private def finsetStats (s : Finset ℕ) (e : ℕ → ℕ) : Stats :=
  ⟨∏ p ∈ s, p ^ e p, radical s, unreducedNum s e, additive s e⟩

private lemma num_insert (s : Finset ℕ) (e : ℕ → ℕ) {p : ℕ} (hp : p ∉ s) :
    unreducedNum (insert p s) e = unreducedNum s e * p + e p * radical s := by
  rw [unreducedNum, sum_insert hp, erase_insert hp, add_comm]
  congr 1
  rw [unreducedNum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hpq : p ≠ q := fun h => hp (h ▸ hq)
  rw [erase_insert_of_ne hpq, radical, prod_insert (fun h => hp (mem_of_mem_erase h))]
  change e q * (p * radical (s.erase q)) = e q * radical (s.erase q) * p
  ac_rfl

private lemma nextStats_eq (s : Finset ℕ) (e : ℕ → ℕ) {p : ℕ}
    (hp : p ∉ s) (he : e p ≠ 0) :
    nextStats (finsetStats s e) p (e p) (primorialBelow p) = finsetStats (insert p s) e := by
  rw [nextStats, if_neg he]
  simp [finsetStats, radical, additive, num_insert, hp, mul_comm, add_comm]

private lemma build_eq (l : List ℕ) (e : ℕ → ℕ) (hd : l.Nodup) :
    build (weights l) e emptyStats = finsetStats (l.toFinset.filter fun p => e p ≠ 0) e := by
  induction l using List.reverseRecOn with
  | nil => simp [weights, build, emptyStats, finsetStats, radical, unreducedNum, additive]
  | append_singleton l p ih =>
    have hn : p ∉ l := by
      intro hm
      have h := List.nodup_append.mp hd
      exact h.2.2 p hm p (by simp) rfl
    have hdl : l.Nodup := (List.nodup_append.mp hd).1
    have hset : (l ++ [p]).toFinset = insert p l.toFinset := by
      ext q
      simp
    rw [weights, List.map_append, build, List.foldl_append]
    change nextStats (build (weights l) e emptyStats) p (e p) (primorialBelow p) = _
    rw [ih hdl, hset, Finset.filter_insert]
    split
    · rename_i he
      exact nextStats_eq _ e (fun hh => hn (List.mem_toFinset.mp (mem_filter.mp hh).1)) he
    · rename_i he
      simp [nextStats, not_ne_iff.mp he]

private lemma primeList_toFinset : primeList.toFinset = (range 47).filter Nat.Prime := by
  decide +kernel

private lemma prime_mem_list {p : ℕ} (hp : p.Prime) (hle : p < 47) : p ∈ primeList := by
  rw [← List.mem_toFinset, primeList_toFinset, mem_filter, mem_range]
  exact ⟨hle, hp⟩

private lemma prime_of_mem_list {p : ℕ} (hp : p ∈ primeList) : p.Prime := by
  have h := List.mem_toFinset.mpr hp
  rw [primeList_toFinset] at h
  exact (mem_filter.mp h).2

private lemma stats_eq_of_small_primes {n : ℕ} (hn : 0 < n)
    (hs : ∀ p ∈ n.primeFactors, p < 47) :
    build primeWeights n.factorization emptyStats =
      ⟨n, radical n.primeFactors, unreducedNum n.primeFactors n.factorization,
        additive n.primeFactors n.factorization⟩ := by
  have hset : (primeList.toFinset.filter fun p => n.factorization p ≠ 0) = n.primeFactors := by
    ext p
    rw [mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
    exact and_iff_right_of_imp fun h => List.mem_toFinset.mpr <|
      prime_mem_list (Nat.prime_of_mem_primeFactors (by simpa using Finsupp.mem_support_iff.mpr h))
        (hs p (by simpa using Finsupp.mem_support_iff.mpr h))
  rw [← weights_primeList, build_eq _ _ (by decide +kernel), hset, finsetStats,
    ← Nat.prod_primeFactors_pow_factorization hn.ne']

private lemma numerator_pos {n : ℕ} (hm : n.primeFactors.Nonempty) :
    0 < unreducedNum n.primeFactors n.factorization := by
  obtain ⟨p, hp⟩ := hm
  have hle : n.factorization p * radical (n.primeFactors.erase p) ≤
      unreducedNum n.primeFactors n.factorization :=
    Finset.single_le_sum
      (f := fun q => n.factorization q * radical (n.primeFactors.erase q))
      (fun _ _ => Nat.zero_le _) hp
  exact (Nat.mul_pos (exponent_pos hp)
    (radical_pos fun _ h => Nat.prime_of_mem_primeFactors (mem_of_mem_erase h))).trans_le hle

private theorem factorization_certificate {n : ℕ} (h : n < bound) (hn : 0 < n)
    (ha : Admissible n) (hdiv : additive n.primeFactors n.factorization ∣
      unreducedNum n.primeFactors n.factorization) (hempty : n.primeFactors.Nonempty) :
    (⟨n, radical n.primeFactors, unreducedNum n.primeFactors n.factorization,
      additive n.primeFactors n.factorization⟩ : Stats).Valid := by
  have hpos := numerator_pos hempty
  have hs := no_large_primes hn h.le hdiv hpos
  have he := stats_eq_of_small_primes hn hs
  have hpe (x : ℕ × ℕ) (hx : x ∈ primeWeights) :
      0 < x.1 ∧ n.factorization x.1 < x.1 := by
    have hx' : x.1 ∈ primeList := by
      rw [← weights_primeList] at hx
      obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hx
      exact (congrArg Prod.fst hpw) ▸ hp
    have hp := (prime_of_mem_list hx').pos
    refine ⟨hp, ?_⟩
    by_cases hs' : x.1 ∈ n.primeFactors
    · exact ha _ hs'
    · have hz : n.factorization x.1 = 0 := Finsupp.notMem_support_iff.mp (by simpa using hs')
      simpa [hz] using hp
  have hcheck := checkBelow_sound n.factorization hpe (by simpa [he] using h)
  rwa [he] at hcheck

theorem agrees_below_bound {n : ℕ} (h : n < bound) : InA401730 n ↔ InA401732 n := by
  constructor
  · rintro ⟨hn, ha, hdiv⟩
    refine ⟨hn, ha, ?_⟩
    rw [reciprocalSum_num ha] at hdiv ⊢
    norm_cast at hdiv ⊢
    by_cases hempty : n.primeFactors.Nonempty
    · have hcheck := (factorization_certificate h hn ha hdiv hempty).1
      exact (hcheck.resolve_right (fun hc => hc hdiv)).antisymm
        (Nat.le_of_dvd (numerator_pos hempty) hdiv)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
      simp [unreducedNum, additive]
  · rintro ⟨hn, ha, hEq⟩
    exact ⟨hn, ha, hEq ▸ dvd_rfl⟩

private theorem common_sound (n : ℕ) (hn : n ∈ common) : n < bound ∧ InA401732 n := by
  let checked (k : ℕ) :=
    decide (k < bound ∧ 0 < k ∧ (∀ p ∈ k.primeFactors, k.factorization p < p) ∧
      unreducedNum k.primeFactors k.factorization = additive k.primeFactors k.factorization)
  have h : common.all checked = true := by decide +kernel
  obtain ⟨hbound, hpos, ha, heq⟩ := of_decide_eq_true (List.all_eq_true.mp h n hn)
  exact ⟨hbound, hpos, ha, (reciprocalSum_num ha).trans (congrArg Int.ofNat heq)⟩

theorem common_iff {n : ℕ} : n ∈ common ↔ n < bound ∧ InA401732 n := by
  refine ⟨common_sound n, ?_⟩
  rintro ⟨h, hn, ha, hEq⟩
  rw [reciprocalSum_num ha] at hEq
  norm_cast at hEq
  by_cases hs : n.primeFactors.Nonempty
  · have hdiv : additive n.primeFactors n.factorization ∣
        unreducedNum n.primeFactors n.factorization := hEq ▸ dvd_rfl
    exact (factorization_certificate h hn ha hdiv hs).2 hEq
  · have hp := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty] at hp
    rw [hp]
    simp [common]

/-- The values below the first difference in either strictly increasing enumeration. -/
noncomputable def belowBound (predicate : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.Iio bound).filter predicate

theorem common_values : belowBound InA401730 = common.toFinset ∧
    belowBound InA401732 = common.toFinset := by
  classical
  constructor <;> ext n
  · simp only [belowBound, Finset.mem_filter, Finset.mem_Iio, List.mem_toFinset]
    exact ⟨fun ⟨h, hn⟩ => common_iff.mpr ⟨h, (agrees_below_bound h).mp hn⟩,
      fun hc => let ⟨h, hn⟩ := common_iff.mp hc; ⟨h, (agrees_below_bound h).mpr hn⟩⟩
  · simpa only [belowBound, Finset.mem_filter, Finset.mem_Iio, List.mem_toFinset] using
      (common_iff (n := n)).symm

theorem common_count : (belowBound InA401730).card = 9 ∧
    (belowBound InA401732).card = 9 := by
  rw [common_values.1, common_values.2]
  decide +kernel

theorem bound_admissible : Admissible bound := by
  unfold Admissible
  decide +kernel

theorem witness_reciprocal_numerator : (reciprocalSum bound).num = 135504 := by
  rw [reciprocalSum_num bound_admissible]
  have h : unreducedNum bound.primeFactors bound.factorization = 135504 := by decide +kernel
  exact_mod_cast h

theorem witness_additive : additive bound.primeFactors bound.factorization = 67752 := by
  decide +kernel

/-- The first element of A401730 missing from A401732. -/
theorem first_difference :
    InA401730 50726876775575 ∧ ¬ InA401732 50726876775575 ∧
      ∀ n < 50726876775575, InA401730 n ↔ InA401732 n := by
  change InA401730 bound ∧ ¬ InA401732 bound ∧ ∀ n < bound, InA401730 n ↔ InA401732 n
  refine ⟨⟨by decide, bound_admissible, ?_⟩, ?_, fun _ h => agrees_below_bound h⟩
  · rw [witness_additive, witness_reciprocal_numerator]
    decide
  · rintro ⟨_, _, h⟩
    rw [witness_additive, witness_reciprocal_numerator] at h
    contradiction

theorem later_A401732 : ∃ k, bound < k ∧ InA401732 k := by
  have ha : Admissible 627503752500625 := by
    unfold Admissible
    decide +kernel
  refine ⟨627503752500625, by decide, by decide, ha, ?_⟩
  rw [reciprocalSum_num ha]
  decide +kernel

/-- The tenth term of A401730 is absent from A401732, and their first nine terms coincide. -/
theorem first_difference_at_index_10 :
    InA401730 bound ∧ ¬ InA401732 bound ∧
      (belowBound InA401730).card = 9 ∧ belowBound InA401730 = belowBound InA401732 ∧
      (∃ k, bound < k ∧ InA401732 k) :=
  ⟨first_difference.1, first_difference.2.1, common_count.1,
    common_values.1.trans common_values.2.symm, later_A401732⟩

#print axioms first_difference_at_index_10

#print axioms first_difference

end FrontierMath.OeisA401730
