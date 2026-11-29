import FrontierMath.OeisA251758Defs
import FrontierMath.OeisA251758Sort
import Lean.Elab.Tactic.Omega

namespace FrontierMath.A251758

/-- An elementary prime predicate, phrased in terms of all positive divisors. -/
def FactorPrime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Factor pairs in strictly increasing prime order with positive multiplicities. -/
inductive GoodFactors : List (Nat × Nat) → Prop where
  | nil : GoodFactors []
  | cons {p e fs} (prime : FactorPrime p) (positive : 0 < e)
      (next : ∀ f ∈ fs, p < f.1) (free : ¬ p ∣ factorProduct fs)
      (tail : GoodFactors fs) : GoodFactors ((p,e) :: fs)

private theorem exists_least {P : Nat → Prop} (w : Nat) (hw : P w) :
    ∃ p, P p ∧ ∀ d, P d → p ≤ d := by
  classical
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases h : ∃ d < w, P d
    · obtain ⟨d, hd, hd'⟩ := h
      exact ih d hd hd'
    · exact ⟨w, hw, fun d hd => by
        by_cases hlt : d < w
        · exact False.elim (h ⟨d, hlt, hd⟩)
        · omega⟩

private theorem strip_power (p n : Nat) (hp : 1 < p) (hn : 0 < n) :
    ∃ e u, 0 < u ∧ ¬ p ∣ u ∧ n = p^e*u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨v, hv⟩ := hd
      have hvpos : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ hn)
      have hvlt : v < n := hv ▸ (Nat.lt_mul_iff_one_lt_left hvpos).2 hp
      obtain ⟨e, u, hu, hf, hprod⟩ := ih v hvlt hvpos
      exact ⟨e+1, u, hu, hf, by rw [hv, hprod, Nat.pow_succ']; simp [Nat.mul_assoc]⟩
    · exact ⟨0, n, hn, hd, by simp⟩

theorem GoodFactors.site {fs : List (Nat × Nat)} (hg : GoodFactors fs)
    {f : Nat × Nat} (hf : f ∈ fs) :
    FactorPrime f.1 ∧ 0 < f.2 ∧ f.1 ∣ factorProduct fs := by
  induction hg with
  | nil => simp at hf
  | @cons p e fs hp he _ _ _ ih =>
    rcases List.mem_cons.mp hf with rfl | ht
    · refine ⟨hp, he, ?_⟩
      cases e with
      | zero => omega
      | succ e =>
        have hd : p ∣ p ^ (e+1) := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _
        exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
    · obtain ⟨hp', he', hd⟩ := ih ht
      exact ⟨hp', he', Nat.dvd_trans hd (Nat.dvd_mul_left _ _)⟩

theorem exists_goodFactors (n : Nat) (hn : 0 < n) :
    ∃ fs, GoodFactors fs ∧ factorProduct fs = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 1
    · exact ⟨[], .nil, he.symm⟩
    obtain ⟨p, ⟨hp, hpn⟩, hmin⟩ := exists_least (P := fun d => 1 < d ∧ d ∣ n)
      n ⟨by omega, Nat.dvd_refl _⟩
    have hprime : FactorPrime p := by
      refine ⟨hp, fun d hd => ?_⟩
      have hpos := Nat.pos_of_dvd_of_pos hd (by omega : 0 < p)
      by_cases h1 : d = 1
      · exact .inl h1
      · exact .inr (Nat.le_antisymm (Nat.le_of_dvd (by omega) hd)
          (hmin d ⟨by omega, Nat.dvd_trans hd hpn⟩))
    obtain ⟨e, u, hu, hfree, hprod⟩ := strip_power p n hp hn
    have hepos : 0 < e := by
      cases e with
      | zero => simp at hprod; exact False.elim (hfree (hprod ▸ hpn))
      | succ => omega
    have hu_lt : u < n := hprod ▸ (Nat.lt_mul_iff_one_lt_left hu).2
      (Nat.one_lt_pow (by omega) hp)
    obtain ⟨fs, hg, hfs⟩ := ih u hu_lt hu
    refine ⟨(p,e) :: fs, .cons hprime hepos ?_ (hfs ▸ hfree) hg, ?_⟩
    · intro f hf
      obtain ⟨hfprime, _, hd⟩ := hg.site hf
      rw [hfs] at hd
      have hle := hmin f.1 ⟨hfprime.1, Nat.dvd_trans hd (hprod ▸ Nat.dvd_mul_left _ _)⟩
      by_cases hsame : f.1 = p
      · exact False.elim (hfree (hsame ▸ hd))
      · omega
    · simpa [factorProduct, hfs] using hprod.symm

theorem GoodFactors.primes_sorted {fs : List (Nat × Nat)} (hg : GoodFactors fs) :
    (fs.map Prod.fst).Pairwise (· < ·) := by
  induction hg with
  | nil => simp
  | cons _ _ hn _ _ ih =>
    simp only [List.map_cons, List.pairwise_cons]
    exact ⟨fun p hp => by obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp; exact hn f hf, ih⟩

private theorem FactorPrime.dvd_power {p : Nat} (hp : FactorPrime p) (e d : Nat)
    (hd : d ∣ p ^ e) : ∃ j ≤ e, d = p ^ j := by
  induction e generalizing d with
  | zero =>
    exact ⟨0, Nat.le_refl _, Nat.eq_one_of_dvd_one hd⟩
  | succ e ih =>
    rw [Nat.pow_succ] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i, hi, rfl⟩ := ih a ha
    rcases hp.2 b hb with rfl | rfl
    · exact ⟨i, by omega, by simp⟩
    · exact ⟨i+1, by omega, rfl⟩

private theorem pow_dvd_larger (p : Nat) {i j : Nat} (h : i ≤ j) : p ^ i ∣ p ^ j :=
  ⟨p^(j-i), by rw [← Nat.pow_add]; congr 1; omega⟩

theorem GoodFactors.mem_factorDivisors {fs : List (Nat × Nat)} (hg : GoodFactors fs)
    (d : Nat) : d ∈ factorDivisors fs ↔ d ∣ factorProduct fs := by
  induction hg generalizing d with
  | nil =>
    simp only [factorDivisors, List.mem_singleton, factorProduct]
    exact ⟨fun h => h ▸ Nat.dvd_refl _, Nat.eq_one_of_dvd_one⟩
  | @cons p e fs hp _ _ _ _ ih =>
    simp only [factorDivisors, List.mem_flatMap, List.mem_range, List.mem_map, factorProduct]
    constructor
    · rintro ⟨i, hi, x, hx, rfl⟩
      exact Nat.mul_dvd_mul (pow_dvd_larger p (by omega)) ((ih x).mp hx)
    · intro hd
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
      obtain ⟨i, hi, rfl⟩ := hp.dvd_power e a ha
      exact ⟨i, by omega, b, (ih b).mpr hb, rfl⟩

private theorem exponent_unique {p x y : Nat} (hp : 0 < p)
    (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) {i j : Nat}
    (hh : p ^ i * x = p ^ j * y) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at hh
      exact False.elim (hx ⟨_, hh⟩)
  | succ i ih =>
    cases j with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at hh
      exact False.elim (hy ⟨_, hh.symm⟩)
    | succ j =>
      simp only [Nat.pow_succ', Nat.mul_assoc] at hh
      exact congrArg Nat.succ (ih (Nat.eq_of_mul_eq_mul_left hp hh))

theorem GoodFactors.nodup_factorDivisors {fs : List (Nat × Nat)} (hg : GoodFactors fs) :
    (factorDivisors fs).Nodup := by
  induction hg with
  | nil => simp [factorDivisors]
  | @cons p e fs hp _ _ hfree htail ih =>
    change List.Pairwise (· ≠ ·) ((List.range (e+1)).flatMap _)
    apply List.pairwise_flatMap.mpr
    refine ⟨?_, ?_⟩
    · intro i _
      apply List.pairwise_map.mpr
      exact ih.imp fun hne heq => hne (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by have := hp.1; omega : 0 < p)) heq)
    · apply List.nodup_range.imp
      intro i j hij x hx y hy heq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      apply hij
      exact exponent_unique (by have := hp.1; omega)
        (fun hd => hfree (Nat.dvd_trans hd ((htail.mem_factorDivisors a).mp ha)))
        (fun hd => hfree (Nat.dvd_trans hd ((htail.mem_factorDivisors b).mp hb))) heq

theorem GoodFactors.factorProduct_pos {fs : List (Nat × Nat)} (hg : GoodFactors fs) :
    0 < factorProduct fs := by
  induction hg with
  | nil => exact Nat.zero_lt_one
  | cons hp _ _ _ _ ih => exact Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) ih

theorem GoodFactors.power_le {fs : List (Nat × Nat)} (hg : GoodFactors fs)
    {f : Nat × Nat} (hf : f ∈ fs) : f.1 ^ f.2 ≤ factorProduct fs := by
  induction hg with
  | nil => simp at hf
  | @cons p e fs hp _ _ _ htail ih =>
    rcases List.mem_cons.mp hf with rfl | ht
    · exact Nat.le_mul_of_pos_right _ htail.factorProduct_pos
    · exact Nat.le_trans (ih ht) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by have := hp.1; omega)))

theorem GoodFactors.prod_primes_le {fs : List (Nat × Nat)} (hg : GoodFactors fs) :
    (fs.map Prod.fst).prod ≤ factorProduct fs := by
  induction hg with
  | nil => exact Nat.le_refl _
  | @cons p e fs hp he _ _ _ ih =>
    have hpow := Nat.pow_le_pow_right (by have := hp.1; omega : 0 < p) he
    exact Nat.mul_le_mul (by simpa using hpow) ih

private theorem FactorPrime.dvd_mul_or {p a b : Nat} (hp : FactorPrime p)
    (hd : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  obtain ⟨u, v, ha, hb, huv⟩ := Nat.dvd_mul.mp hd
  have hh : u ∣ p := ⟨v, huv.symm⟩
  rcases hp.2 u hh with rfl | rfl
  · simp at huv; exact .inr (huv ▸ hb)
  · exact .inl ha

private theorem FactorPrime.dvd_pow_imp {p a e : Nat} (hp : FactorPrime p)
    (hd : p ∣ a^e) : p ∣ a := by
  induction e with
  | zero =>
    have h1 := Nat.eq_one_of_dvd_one hd
    have := hp.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at hd
    exact (hp.dvd_mul_or hd).elim ih id

private theorem no_other_prime {p : Nat} (hp : FactorPrime p) (fs : List (Nat × Nat))
    (hps : ∀ f ∈ fs, FactorPrime f.1 ∧ p < f.1) : ¬ p ∣ factorProduct fs := by
  induction fs with
  | nil =>
    intro hd
    have := Nat.eq_one_of_dvd_one hd
    have := hp.1
    omega
  | cons f fs ih =>
    intro hd
    rcases hp.dvd_mul_or hd with hl | hr
    · have ⟨hq, hlt⟩ := hps f (by simp)
      have h := hq.2 p (hp.dvd_pow_imp hl)
      have := hp.1
      omega
    · exact ih (fun g hg => hps g (by simp [hg])) hr

theorem GoodFactors.of_primes {fs : List (Nat × Nat)}
    (hord : (fs.map Prod.fst).Pairwise (· < ·))
    (hps : ∀ f ∈ fs, FactorPrime f.1 ∧ 0 < f.2) : GoodFactors fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨p,e⟩ := f
    obtain ⟨hp,he⟩ := hps (p,e) (by simp)
    have hord' := List.pairwise_cons.mp hord
    have hgt : ∀ g ∈ fs, p < g.1 := fun g hg => hord'.1 g.1 (List.mem_map.mpr ⟨g,hg,rfl⟩)
    exact .cons hp he hgt (no_other_prime hp fs (fun g hg =>
      ⟨(hps g (by simp [hg])).1, hgt g hg⟩))
      (ih hord'.2 (fun g hg => hps g (by simp [hg])))

theorem primeBasis_primes (p : Nat) (hp : p ∈ primeBasis) : FactorPrime p := by
  have hbounded : ∀ q : Fin 38, q.val ∈ primeBasis →
      1 < q.val ∧ ∀ d : Fin 38, d.val ∣ q.val → d.val = 1 ∨ d.val = q.val := by decide
  have hle : ∀ q ∈ primeBasis, q < 38 := by decide +revert
  obtain ⟨h1, hd⟩ := hbounded ⟨p, hle p hp⟩ hp
  change 1 < p at h1
  refine ⟨h1, fun d hd' => ?_⟩
  have hdle := Nat.le_of_dvd (by omega : 0 < p) hd'
  exact hd ⟨d, by have := hle p hp; omega⟩ hd'

private theorem aligned_scale {xs ys : List Nat} (h : AlignedLE xs ys)
    {a b : Nat} (hab : a ≤ b) :
    AlignedLE (xs.map (a*·)) (ys.map (b*·)) := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons (Nat.mul_le_mul hab hxy) ih

private theorem aligned_append {as bs cs ds : List Nat}
    (h₁ : AlignedLE as bs) (h₂ : AlignedLE cs ds) : AlignedLE (as++cs) (bs++ds) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

private theorem aligned_flatMap (ls : List Nat) (f g : Nat → List Nat)
    (h : ∀ i, AlignedLE (f i) (g i)) : AlignedLE (ls.flatMap f) (ls.flatMap g) := by
  induction ls with
  | nil => exact .nil
  | cons i _ ih => exact aligned_append (h i) ih

/-- Replacing ordered primes coordinatewise by smaller primes shrinks every
divisor in the unsorted exponent enumeration and the full product. -/
theorem aligned_factorization {ps qs : List Nat} (h : AlignedLE ps qs) (es : List Nat) :
    AlignedLE (factorDivisors (ps.zip es)) (factorDivisors (qs.zip es)) ∧
    factorProduct (ps.zip es) ≤ factorProduct (qs.zip es) := by
  induction h generalizing es with
  | nil => exact ⟨.cons (Nat.le_refl _) .nil, Nat.le_refl _⟩
  | @cons p q ps qs hp _ ih =>
    cases es with
    | nil => exact ⟨.cons (Nat.le_refl _) .nil, Nat.le_refl _⟩
    | cons e es =>
      have ⟨ht, hu⟩ := ih es
      exact ⟨aligned_flatMap _ _ _ (fun i => aligned_scale ht (Nat.pow_le_pow_left hp i)),
        Nat.mul_le_mul (Nat.pow_le_pow_left hp e) hu⟩

private theorem goodFactors_zip_of {ps es : List Nat}
    (hs : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, FactorPrime p)
    (he : ∀ e ∈ es, 0 < e) : GoodFactors (ps.zip es) := by
  apply GoodFactors.of_primes
  · induction ps generalizing es with
    | nil => simp
    | cons p ps ih =>
      cases es with
      | nil => simp
      | cons e es =>
        change List.Pairwise (· < ·) (p :: (ps.zip es).map Prod.fst)
        apply List.pairwise_cons.mpr
        refine ⟨?_, ih (List.pairwise_cons.mp hs).2 (fun q hq => hp q (by simp [hq]))
          (fun a ha => he a (by simp [ha]))⟩
        intro q hq
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
        exact (List.pairwise_cons.mp hs).1 _ (List.of_mem_zip hf).1
  · intro f hf
    have h := List.of_mem_zip hf
    exact ⟨hp _ h.1, he _ h.2⟩

theorem goodFactors_zip_basis {es : List Nat} (he : ∀ e ∈ es, 0 < e) :
    GoodFactors (primeBasis.zip es) :=
  goodFactors_zip_of (by decide) primeBasis_primes he

end FrontierMath.A251758
