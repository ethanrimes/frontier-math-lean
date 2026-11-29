import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
/-! A counterexample to the small-prime-factor question in OEIS A398342. -/
namespace FrontierMath.A398342
open Finset

private def expBound : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | _ => 9

private def errBound : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 14 | 5 => 22 | _ => 36

private theorem bounds_step {s e : ℕ} (he : 0 < e) (h : s+e ≤ 6) :
    e * expBound s ≤ expBound (s+e) ∧
    ∃ t, errBound (s+e) = e*errBound s + t ∧
      errBound s + 100*expBound s ≤ 53*t := by
  have tab : ∀ i j : Fin 7, 0 < j.val → i.val+j.val ≤ 6 →
      j.val * expBound i.val ≤ expBound (i.val+j.val) ∧
      errBound i.val + 100*expBound i.val ≤
        53*(errBound (i.val+j.val) - j.val*errBound i.val) ∧
      j.val*errBound i.val ≤ errBound (i.val+j.val) := by decide
  obtain ⟨h₁,h₂,h₃⟩ := tab ⟨s, by omega⟩ ⟨e, by omega⟩ he h
  exact ⟨h₁, _, (Nat.add_sub_of_le h₃).symm, h₂⟩

private def den (S : Finset ℕ) := ∏ p ∈ S, p
private def num (S : Finset ℕ) (v : ℕ → ℕ) := ∏ p ∈ S, (v p*p+1)
private def exps (S : Finset ℕ) (v : ℕ → ℕ) := ∏ p ∈ S, v p

private theorem bounds (S : Finset ℕ) (v : ℕ → ℕ)
    (hp : ∀ p ∈ S, 53 ≤ p ∧ 0 < v p) (hs : ∑ p ∈ S, v p ≤ 6) :
    exps S v ≤ expBound (∑ p ∈ S, v p) ∧
    100*num S v ≤ (100*exps S v + errBound (∑ p ∈ S, v p))*den S := by
  induction S using Finset.induction_on with
  | empty => simp [den,num,exps,expBound,errBound]
  | @insert p S hnot ih =>
    obtain ⟨h53,hv⟩ := hp p (mem_insert_self ..)
    have hrest := fun q (hq : q ∈ S) => hp q (mem_insert_of_mem hq)
    rw [sum_insert hnot, Nat.add_comm] at hs
    obtain ⟨hE,hN⟩ := ih hrest (by omega)
    obtain ⟨hstep,t,ht,ht53⟩ := bounds_step hv hs
    simp only [den,num,exps,prod_insert hnot,sum_insert hnot]
    change v p * exps S v ≤ _ ∧ 100*((v p*p+1)*num S v) ≤
      (100*(v p*exps S v)+errBound (v p+∑ q ∈ S, v q))*(p*den S)
    rw [Nat.add_comm (v p),ht]
    refine ⟨(Nat.mul_le_mul_left _ hE).trans hstep, ?_⟩
    have hcoef : errBound (∑ q ∈ S, v q) + 100 * exps S v ≤ p*t :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 100 hE) _).trans
        (ht53.trans (Nat.mul_le_mul_right t h53))
    have h1 := Nat.mul_le_mul_left (v p*p+1) hN
    have h2 := Nat.mul_le_mul_right (den S) hcoef
    grind only

private theorem no_internal_support (S : Finset ℕ) (v : ℕ → ℕ)
    (hne : S.Nonempty) (hp : ∀ p ∈ S, 53 ≤ p ∧ 0 < v p)
    (hs : ∑ p ∈ S, v p ≤ 6) : ¬den S ∣ num S v := by
  have hlt : exps S v * den S < num S v := by
    unfold exps den num
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_lt_prod_of_nonempty
    · intro p h
      exact Nat.mul_pos (hp p h).2 (by have := (hp p h).1; omega)
    · intro p h; omega
    · exact hne
  have hden : 0 < den S := Finset.prod_pos fun p h => by have := (hp p h).1; omega
  obtain ⟨_,hN⟩ := bounds S v hp hs
  have herr : errBound (∑ p ∈ S, v p) < 100 := by
    generalize (∑ p ∈ S, v p) = s at *
    exact (by decide : ∀ i : Fin 7, errBound i.val < 100) ⟨s, by omega⟩
  rintro ⟨j,hj⟩
  rw [hj] at hlt hN
  have hEj : exps S v < j := by exact Nat.lt_of_mul_lt_mul_right (by simpa [Nat.mul_comm] using hlt)
  have hscale : 100*j ≤ 100*exps S v + errBound (∑ p ∈ S, v p) := by
    apply Nat.le_of_mul_le_mul_right _ hden
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hN
  omega

/-- The product criterion in the OEIS entry, expressed on a prime factorization.
Each prime power p^e contributes 1+ep to the sum of the radicals of the divisors. -/
def IsTerm (n : ℕ) : Prop := ∃ (S : Finset ℕ) (v : ℕ → ℕ),
  (∀ p ∈ S, Nat.Prime p ∧ 0 < v p) ∧
  n = ∏ p ∈ S, p ^ v p ∧ den S ∣ num S v

private abbrev B := 549400309952

theorem witness_isTerm : IsTerm B := by
  let v : ℕ → ℕ := fun p => if p = 2 then 6 else if p = 13 then 4 else if p = 53 then 2 else 1
  refine ⟨{2,13,53,107}, v, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide

private lemma powers_le (T S : Finset ℕ) (v : ℕ → ℕ)
    (hsub : T ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p ∧ 0 < v p) :
    ∏ p ∈ T, p^v p ≤ ∏ p ∈ S, p^v p := by
  apply Finset.prod_le_prod_of_subset_of_one_le hsub
  · intro p h; exact Nat.zero_le _
  · intro p h _; exact Nat.one_le_pow _ _ (hp p h).1.pos

private lemma high_budget (T S : Finset ℕ) (v : ℕ → ℕ) (hsub : T ⊆ S)
    (hhigh : ∀ p ∈ T, 53 ≤ p) (hp : ∀ p ∈ S, Nat.Prime p ∧ 0 < v p)
    (hB : (∏ p ∈ S, p^v p) ≤ B) : ∑ p ∈ T, v p ≤ 6 := by
  have hpow : 53^(∑ p ∈ T, v p) ≤ B := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p h =>
      Nat.pow_le_pow_left (hhigh p h) _).trans ((powers_le T S v hsub hp).trans hB)
  by_contra h
  have := (Nat.pow_le_pow_right (n := 53) (by decide) (show 7 ≤ ∑ p ∈ T, v p by omega)).trans hpow
  exact (by decide : ¬(53^7 ≤ B)) this

private lemma strip (S : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) :
    (if p ∈ S then f p else 1) * (∏ q ∈ S.erase p, f q) = ∏ q ∈ S, f q := by
  by_cases h : p ∈ S
  · simpa [h] using S.mul_prod_erase f h
  · simp [h]

private lemma incoming (T S : Finset ℕ) (v : ℕ → ℕ) (c : ℕ)
    (hsub : T ⊆ S) (hT : T.Nonempty) (high : ∀ p ∈ T, 53 ≤ p)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ 0 < v p)
    (hB : (∏ p ∈ S, p^v p) ≤ B) (hterm : den S ∣ num S v)
    (hsplit : num S v = c * num T v) : ∃ p ∈ T, p ∣ c := by
  by_contra h
  have hc : Nat.Coprime (den T) c := Nat.coprime_prod_left_iff.mpr fun p hmem =>
    (hp p (hsub hmem)).1.coprime_iff_not_dvd.mpr (fun hd => h ⟨p,hmem,hd⟩)
  have hd : den T ∣ num S v :=
    (Finset.prod_dvd_prod_of_subset T S id hsub).trans hterm
  rw [hsplit] at hd
  exact no_internal_support T v hT (fun p h => ⟨high p h,(hp p (hsub h)).2⟩)
    (high_budget T S v hsub high hp hB) (hc.dvd_of_dvd_mul_left hd)

private lemma bad_factor {n : ℕ} (hn : IsTerm n) (hd : 107 ∣ n) (hb : n ≤ B) :
    ∃ q, Nat.Prime q ∧ q ∣ n ∧ q < 107 ∧ ¬q ∣ 106 := by
  obtain ⟨S,v,hp,rfl,ht⟩ := hn
  have pdvd (p) (h : p ∈ S) : p ∣ ∏ q ∈ S, q^v q :=
    (dvd_pow_self p (Nat.ne_of_gt (hp p h).2)).trans (Finset.dvd_prod_of_mem _ h)
  have h107 : 107 ∈ S := by
    by_contra hh
    have hc : Nat.Coprime 107 (∏ p ∈ S, p ^ v p) :=
      Nat.coprime_prod_right_iff.mpr fun p h =>
        ((show Nat.Prime 107 by decide).coprime_iff_not_dvd.mpr fun d =>
          hh (((Nat.prime_dvd_prime_iff_eq (by decide) (hp p h).1).mp d) ▸ h)).pow_right _
    exact ((show Nat.Prime 107 by decide).coprime_iff_not_dvd.mp hc) hd
  by_contra hbad
  have small (p : ℕ) (h : p ∈ S) (hlt : p < 107) : p=2 ∨ p=53 := by
    have hd106 : p ∣ 106 := by
      by_contra hn
      exact hbad ⟨p,(hp p h).1,pdvd p h,hlt,hn⟩
    exact (by decide : ∀ q : Fin 107, Nat.Prime q.val → q.val ∣ 106 →
        q.val=2 ∨ q.val=53) ⟨p,hlt⟩ (hp p h).1 hd106
  let T := S.erase 2
  have ts : T ⊆ S := Finset.erase_subset _ _
  have th : ∀ p ∈ T, 53 ≤ p := by
    intro p h
    have hne := (Finset.mem_erase.mp h).1
    by_cases hh : p < 107
    · rcases small p (ts h) hh with ha|ha <;> omega
    · omega
  have ht107 : 107 ∈ T := Finset.mem_erase.mpr ⟨by decide,h107⟩
  let a := if 2 ∈ S then v 2 else 0
  have h2bound : 2^a ≤ B := by
    by_cases h2 : 2 ∈ S
    · simpa [a,h2] using (powers_le {2} S v (by simp [h2]) hp).trans hb
    · simp [a,h2,B]
  have ha38 : a ≤ 38 := by
    by_contra h
    exact (by decide : ¬2^39 ≤ B) ((Nat.pow_le_pow_right (by decide) (show 39 ≤ a by omega)).trans h2bound)
  have split2 : num S v = (2*a+1)*num T v := by
    have hh := strip S (fun p => v p*p+1) 2
    by_cases h2 : 2 ∈ S
    · simpa [a,h2,T,num,Nat.mul_comm] using hh.symm
    · simp [a,h2,T,num]
  obtain ⟨q,hq,hdiv⟩ := incoming T S v (2*a+1) ts ⟨_,ht107⟩ th hp hb ht split2
  have qle := Nat.le_of_dvd (by omega : 0 < 2*a+1) hdiv
  have qne := (Finset.mem_erase.mp hq).1
  have q53 : q = 53 := (small q (ts hq) (by omega)).resolve_left qne
  subst q
  have ha : a = 26 := by omega
  have h53 := ts hq
  let U := T.erase 53
  have us : U ⊆ S := fun _ h => ts (Finset.mem_of_mem_erase h)
  have u107 : 107 ∈ U := Finset.mem_erase.mpr ⟨by decide,ht107⟩
  have uh : ∀ p ∈ U, 107 ≤ p := by
    intro p h
    by_contra hh
    have h53ne := (Finset.mem_erase.mp h).1
    have h2ne := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1
    rcases small p (us h) (by omega) with hm|hm <;> omega
  have h2 : 2 ∈ S := by
    by_contra hm
    simp [a,hm] at ha
  have v2 : v 2 = 26 := by simpa [a,h2] using ha
  have v53 : v 53 = 1 := by
    have hpos := (hp 53 h53).2
    by_contra hh
    have hpow := Nat.pow_le_pow_right (n := 53) (by decide) (show 2 ≤ v 53 by omega)
    have h107pow := Nat.pow_le_pow_right (n := 107) (by decide) (show 1 ≤ v 107 from (hp 107 h107).2)
    have hl := (powers_le {2,53,107} S v (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption) hp).trans hb
    simp [v2] at hl
    have hmul := Nat.mul_le_mul hpow h107pow
    grind only
  have split53 : num T v = 54*num U v := by
    simpa [num,U,hq,v53] using (strip T (fun p => v p*p+1) 53).symm
  have hsplit : num S v = (53*54)*num U v := by rw [split2,ha,split53,← Nat.mul_assoc]
  obtain ⟨r,hr,hrd⟩ := incoming U S v _ us ⟨_,u107⟩
    (fun p h => by have := uh p h; omega) hp hb ht hsplit
  have hprime := (hp r (us hr)).1
  have hlarge := uh r hr
  rcases hprime.dvd_mul.mp hrd with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 53) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 54) h; omega

/-- The least multiple of 107 in A398342 has a prime factor below 107
which does not divide 106. -/
theorem least_multiple_counterexample :
    ∃ t, IsTerm t ∧ 107 ∣ t ∧ (∀ m, IsTerm m → 107 ∣ m → t ≤ m) ∧
      ∃ q, Nat.Prime q ∧ q ∣ t ∧ q < 107 ∧ ¬ q ∣ 106 := by
  classical
  have hex : ∃ n, IsTerm n ∧ 107 ∣ n := ⟨B,witness_isTerm,by decide⟩
  have ht := Nat.find_spec hex
  exact ⟨Nat.find hex,ht.1,ht.2,fun _ hm hd => Nat.find_min' hex ⟨hm,hd⟩,
    bad_factor ht.1 ht.2 (Nat.find_min' hex ⟨witness_isTerm,by decide⟩)⟩


/-- Product of the distinct prime divisors, with the arithmetic-function convention at zero. -/
def radical : ArithmeticFunction ℕ :=
  ⟨fun n => if n = 0 then 0 else den n.primeFactors, rfl⟩

private lemma radical_mult : radical.IsMultiplicative := by
  refine ⟨by simp [radical,den], ?_⟩
  intro m n hc
  by_cases hm : m = 0
  · subst m; simp
  by_cases hn : n = 0
  · subst n; simp
  simp [radical,den,hm,hn,Nat.primeFactors_mul hm hn,Finset.prod_union hc.disjoint_primeFactors]

private lemma radical_pp {p e : ℕ} (hp : Nat.Prime p) (he : e ≠ 0) :
    radical (p^e) = p := by
  simp [radical,den,Nat.primeFactors_prime_pow he hp,hp.ne_zero]

private lemma radical_sum_pp {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    (ArithmeticFunction.zeta * radical) (p^e) = e*p+1 := by
  rw [ArithmeticFunction.zeta_mul_apply,Nat.sum_divisors_prime_pow hp,Finset.sum_range_succ']
  simp [radical_pp hp (Nat.succ_ne_zero _),radical_mult.map_one]

/-- The defining condition using the divisor sum from the OEIS entry. -/
def DivisorTerm (n : ℕ) : Prop := 0 < n ∧ radical n ∣ ∑ d ∈ n.divisors, radical d

private theorem divisorCriterion (S : Finset ℕ) (v : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ 0 < v p) :
    DivisorTerm (∏ p ∈ S, p^v p) ↔ den S ∣ num S v := by
  have positive : 0 < ∏ p ∈ S, p^v p :=
    Finset.prod_pos fun p h => Nat.pow_pos (hp p h).1.pos
  have pairwise : (S : Set ℕ).Pairwise (fun p q => (p^v p).Coprime (q^v q)) := by
    intro p h q hq hne
    exact (((Nat.coprime_primes (hp p h).1 (hp q hq).1).mpr hne).pow_left _).pow_right _
  rw [DivisorTerm, and_iff_right positive, ← ArithmeticFunction.zeta_mul_apply,
    ArithmeticFunction.IsMultiplicative.map_prod (fun p => p ^ v p) radical_mult S pairwise,
    ArithmeticFunction.IsMultiplicative.map_prod (fun p => p ^ v p)
      (ArithmeticFunction.isMultiplicative_zeta.mul radical_mult) S pairwise]
  have radprod : (∏ p ∈ S, radical (p ^ v p)) = den S := Finset.prod_congr rfl fun p h =>
    radical_pp (hp p h).1 (hp p h).2.ne'
  have sumprod : (∏ p ∈ S, (ArithmeticFunction.zeta * radical) (p ^ v p)) = num S v :=
    Finset.prod_congr rfl fun p h => radical_sum_pp (hp p h).1 _
  rw [radprod,sumprod]

theorem isTerm_iff_divisorTerm (n : ℕ) : IsTerm n ↔ DivisorTerm n := by
  constructor
  · rintro ⟨S,v,hp,rfl,ht⟩
    exact (divisorCriterion S v hp).2 ht
  · intro ht
    have hpos := ht.1
    have hp : ∀ p ∈ n.primeFactors, Nat.Prime p ∧ 0 < n.factorization p := fun p h =>
      ⟨Nat.prime_of_mem_primeFactors h,
        (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors h)⟩
    have heq := Nat.prod_primeFactors_pow_factorization hpos.ne'
    exact ⟨n.primeFactors,n.factorization,hp,heq,
      (divisorCriterion _ _ hp).1 (heq ▸ ht)⟩

theorem divisor_sum_counterexample :
    ∃ t, DivisorTerm t ∧ 107 ∣ t ∧ (∀ m, DivisorTerm m → 107 ∣ m → t ≤ m) ∧
      ∃ q, Nat.Prime q ∧ q ∣ t ∧ q < 107 ∧ ¬ q ∣ 106 := by
  simpa only [← isTerm_iff_divisorTerm] using least_multiple_counterexample

end FrontierMath.A398342
