import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace FrontierMath.OeisA395562

open Finset

/-- Positive integral bases whose nontrivial power is x. -/
def IsRoot (x b : ℕ) : Prop := 0 < b ∧ ∃ k, 2 ≤ k ∧ b^k = x

def PerfectPower (x : ℕ) : Prop := ∃ b, IsRoot x b

noncomputable def rank (x : ℕ) : ℕ := by
  classical exact ((Icc 1 x).filter PerfectPower).card

noncomputable def rootSum (x : ℕ) : ℕ := by
  classical exact ∑ b ∈ (Icc 1 x).filter (IsRoot x), b

private theorem base_ge_two {x b k : ℕ} (hx : 2 ≤ x) (h : b^k=x) : 2 ≤ b := by
  by_contra! hh
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · cases k <;> simp_all <;> omega
  · simp_all; omega

theorem exponent_le_log {x b k : ℕ} (hx : 2 ≤ x) (h : b^k=x) : k ≤ Nat.log 2 x := by
  apply (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
  simpa [← h] using Nat.pow_le_pow_left (base_ge_two hx h) k

/-- Every x>1 has a maximal exponent e. All possible positive exponents of x
are exactly the divisors of e, including e=1 when x is not a perfect power. -/
theorem exists_max_exponent {x : ℕ} (hx : 2 ≤ x) :
    ∃ b e : ℕ, 2 ≤ b ∧ 1 ≤ e ∧ b^e=x ∧ e ≤ Nat.log 2 x ∧
      ∀ k, 1 ≤ k → ((∃ r : ℕ, r^k=x) ↔ k ∣ e) := by
  classical
  let exps := (Icc 1 (Nat.log 2 x)).filter fun k => ∃ r : ℕ, r^k=x
  have one : 1 ∈ exps := mem_filter.mpr ⟨mem_Icc.mpr
    ⟨by decide, exponent_le_log hx (pow_one x)⟩, x, pow_one x⟩
  let e := exps.max' ⟨1,one⟩
  have he : e ∈ exps := max'_mem _ _
  obtain ⟨hmem, b, hb⟩ := mem_filter.mp he
  obtain ⟨he₁,he₂⟩ := mem_Icc.mp hmem
  have hprim (t u : ℕ) (ht : b=t^u) : u ≤ 1 := by
    by_contra! hun
    have htt : t^(u*e)=x := by rw [pow_mul, ← ht, hb]
    have hm : u*e ∈ exps := mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos (by omega) he₁,exponent_le_log hx htt⟩,t,htt⟩
    have hub : u*e ≤ e := le_max' exps _ hm
    have := Nat.mul_lt_mul_of_pos_right hun he₁
    omega
  refine ⟨b,e,base_ge_two hx hb,he₁,hb,he₂,?_⟩
  intro k hk
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨t,ht,_⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega : e ≠ 0)) (hb.trans hr.symm)
    have hup : k / e.gcd k ≤ 1 := hprim t _ ht
    have hg := Nat.gcd_dvd_right e k
    have hmul := Nat.div_mul_cancel hg
    have hq : k / e.gcd k = 1 := by
      apply Nat.le_antisymm hup
      apply Nat.pos_of_ne_zero
      intro h
      simp [h] at hmul
      omega
    rw [hq,one_mul] at hmul
    exact hmul ▸ Nat.gcd_dvd_left e k
  · rintro ⟨j,hj⟩
    exact ⟨b^j, by rw [← pow_mul,Nat.mul_comm j k, ← hj,hb]⟩

theorem exists_maximal_power {x : ℕ} (hx : 2 ≤ x) (hpow : PerfectPower x) :
    ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b^e=x ∧ e ≤ Nat.log 2 x ∧
      ∀ k, 1 ≤ k → ((Nat.nthRoot k x)^k=x ↔ k ∣ e) := by
  obtain ⟨b,e,hb,he,hx',hl,h⟩ := exists_max_exponent hx
  obtain ⟨r,_,k,hk,hr⟩ := hpow
  have hd := (h k (by omega)).mp ⟨r,hr⟩
  have := Nat.le_of_dvd he hd
  refine ⟨b,e,hb,by omega,hx',hl,fun j hj => ?_⟩
  exact (Nat.exists_pow_eq_iff' (by omega : j ≠ 0)).symm.trans (h j hj)

private theorem base_le_value {k b x : ℕ} (hk : 1 ≤ k) (he : b^k=x) : b ≤ x := by
  rw [← he]
  exact Nat.le_self_pow (by omega) _

private theorem power_filter_image (x k : ℕ) (hk : 0 < k) :
    ((Icc 2 x).filter (fun y => (Nat.nthRoot k y)^k=y)) =
      (Icc 2 (Nat.nthRoot k x)).image (fun b => b^k) := by
  ext y
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hy,hyx⟩,he⟩
    refine ⟨_,⟨base_ge_two hy he, (Nat.le_nthRoot_iff hk.ne').2 ?_⟩,he⟩
    rwa [he]
  · rintro ⟨b,⟨hb,hx⟩,rfl⟩
    exact ⟨⟨hb.trans (base_le_value hk rfl),(Nat.le_nthRoot_iff hk.ne').1 hx⟩,
      by rw [Nat.nthRoot_pow hk.ne']⟩

theorem card_power_values (x k : ℕ) (hk : 0 < k) :
    ((Icc 2 x).filter (fun y => (Nat.nthRoot k y)^k=y)).card = (Nat.nthRoot k x)-1 := by
  rw [power_filter_image x k hk,card_image_of_injective _ (Nat.pow_left_injective hk.ne'), Nat.card_Icc]
  omega

private theorem row_indicator {x cap : ℕ} [Decidable (PerfectPower x)] (hx : 2 ≤ x) (hc : Nat.log 2 x ≤ cap) :
    (if PerfectPower x then (1:ℤ) else 0) =
      -(∑ k ∈ Icc 2 cap, if (Nat.nthRoot k x)^k=x then ArithmeticFunction.moebius k else 0) := by
  classical
  obtain ⟨b,e,hb,he,hx',hl,h⟩ := exists_max_exponent hx
  have hd : (Icc 2 cap).filter (fun k => (Nat.nthRoot k x)^k=x) = e.divisors.erase 1 := by
    ext k
    simp only [mem_filter,mem_Icc,mem_erase,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hk,_⟩,hroot⟩
      exact ⟨by omega,(h _ (by omega)).1 ⟨_,hroot⟩,by omega⟩
    · rintro ⟨hne,hk,he'⟩
      have hpos := Nat.pos_of_dvd_of_pos hk he
      have hle := Nat.le_of_dvd he hk
      exact ⟨⟨by omega,by omega⟩,(Nat.exists_pow_eq_iff' (by omega : k ≠ 0)).1 ((h k hpos).2 hk)⟩
  have hPP : PerfectPower x ↔ e ≠ 1 := by
    constructor
    · rintro ⟨r,_,k,hk,hr⟩
      have := Nat.le_of_dvd he ((h k (by omega)).1 ⟨r,hr⟩)
      omega
    · exact fun hne => ⟨b,by omega,e,by omega,hx'⟩
  rw [← sum_filter,hd]
  have hsum := sum_erase_add e.divisors ArithmeticFunction.moebius
    (Nat.mem_divisors.mpr ⟨one_dvd e,by omega⟩ : 1 ∈ e.divisors)
  have heval : ∑ k ∈ e.divisors, ArithmeticFunction.moebius k = if e=1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [heval] at hsum
  by_cases ht : e = 1
  · simp [hPP,ht] at hsum ⊢
  · simp [hPP,ht] at hsum ⊢
    omega

theorem rootSum_eq_exponents {x cap : ℕ} (hx : 2 ≤ x) (hc : Nat.log 2 x ≤ cap) :
    rootSum x = ∑ k ∈ Icc 2 cap, if (Nat.nthRoot k x)^k=x then Nat.nthRoot k x else 0 := by
  classical
  let ks := (Icc 2 cap).filter (fun k => (Nat.nthRoot k x)^k=x)
  have him : (Icc 1 x).filter (IsRoot x) = ks.image (fun k => Nat.nthRoot k x) := by
    ext b
    simp only [mem_filter,mem_Icc,mem_image,ks]
    constructor
    · rintro ⟨_,_,k,hk,hb⟩
      have hroot : Nat.nthRoot k x = b := by rw [← hb,Nat.nthRoot_pow (by omega)]
      exact ⟨k,⟨⟨hk,(exponent_le_log hx hb).trans hc⟩,hroot ▸ hb⟩,hroot⟩
    · rintro ⟨k,⟨⟨hk,_⟩,he⟩,rfl⟩
      have hb := base_ge_two hx he
      exact ⟨⟨by omega, base_le_value (by omega) he⟩,by omega,k,hk,he⟩
  have hinj : Set.InjOn (fun k => Nat.nthRoot k x) (ks : Set ℕ) := by
    intro i hi j hj he
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    apply Nat.pow_right_injective (base_ge_two hx h₁)
    change (Nat.nthRoot i x)^i = (Nat.nthRoot i x)^j
    change Nat.nthRoot i x = Nat.nthRoot j x at he
    rw [h₁, he, h₂]
  rw [rootSum,him,sum_image hinj]
  exact sum_filter _ _

theorem rootSum_eq_divisors {x e : ℕ} (hx : 2 ≤ x) (he : 1 ≤ e)
    (hpow : ∀ k, 1 ≤ k → ((Nat.nthRoot k x)^k=x ↔ k ∣ e)) :
    rootSum x = ∑ k ∈ e.divisors.erase 1, Nat.nthRoot k x := by
  rw [rootSum_eq_exponents hx (le_refl _), ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter,mem_Icc,mem_erase,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hk,_⟩,hroot⟩
    exact ⟨by omega,(hpow k (by omega)).1 hroot,by omega⟩
  · rintro ⟨hne,hd,_⟩
    have hk := Nat.pos_of_dvd_of_pos hd he
    have hf := (hpow k hk).2 hd
    exact ⟨⟨by omega,exponent_le_log hx hf⟩,hf⟩

noncomputable def nontrivialPowers (x : ℕ) : Finset ℕ := by
  classical exact (Icc 2 x).filter PerfectPower

theorem rank_eq_one_add {x : ℕ} (hx : 1 ≤ x) :
    rank x = 1 + (nontrivialPowers x).card := by
  classical
  have hOne : PerfectPower 1 := ⟨1,by decide,2,by decide,by decide⟩
  have hs : (Icc 1 x).filter PerfectPower = insert 1 ((Icc 2 x).filter PerfectPower) := by
    ext y
    simp only [mem_filter,mem_Icc,mem_insert]
    by_cases h : y=1
    · subst y; simp [hx,hOne]
    · constructor
      · rintro ⟨⟨hy,hyx⟩,hp⟩; exact Or.inr ⟨⟨by omega,hyx⟩,hp⟩
      · rintro (he|⟨⟨hy,hyx⟩,hp⟩); exact False.elim (h he); exact ⟨⟨by omega,hyx⟩,hp⟩
  unfold nontrivialPowers
  rw [rank,hs,card_insert_of_notMem (by simp)]
  exact Nat.add_comm _ _

theorem rank_eq_moebius {x cap : ℕ} (hx : 1 ≤ x) (hc : Nat.log 2 x ≤ cap) :
    (rank x : ℤ) = 1 - ∑ k ∈ Icc 2 cap, ArithmeticFunction.moebius k * ((Nat.nthRoot k x : ℤ)-1) := by
  classical
  rw [rank_eq_one_add hx,Nat.cast_add,Nat.cast_one]
  unfold nontrivialPowers
  rw [← sum_boole]
  have hrows := sum_congr (s₁ := Icc 2 x) rfl (fun y hy => row_indicator
    (mem_Icc.mp hy).1 ((Nat.log_mono_right (b := 2) (mem_Icc.mp hy).2).trans hc))
  rw [hrows,sum_neg_distrib,sum_comm,sub_eq_add_neg]
  congr 2
  apply sum_congr rfl
  intro k hk
  have hk' := (mem_Icc.mp hk).1
  have hr : 1 ≤ Nat.nthRoot k x := (Nat.le_nthRoot_iff (by omega)).2 (by simpa using hx)
  have hcast : ((Nat.nthRoot k x - 1 : ℕ) : ℤ) = (Nat.nthRoot k x : ℤ) - 1 := by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℤ) hr)
  rw [← hcast, ← card_power_values x k (by omega), ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro y _
  split <;> simp

theorem rootSum_eq_filter_dvd {x e : ℕ} (hx : 2 ≤ x)
    (hpow : ∀ k, 1 ≤ k → ((Nat.nthRoot k x)^k=x ↔ k ∣ e)) :
    rootSum x = ∑ k ∈ (Icc 2 x.log2).filter (fun k => k ∣ e), Nat.nthRoot k x := by
  rw [Nat.log2_eq_log_two,rootSum_eq_exponents hx (le_refl _),sum_filter]
  apply sum_congr rfl
  intro k hk
  simp only [hpow k (by have := (mem_Icc.mp hk).1; omega)]

end FrontierMath.OeisA395562
