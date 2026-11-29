import FrontierMath.OeisA251758Insertion
import FrontierMath.OeisA251758Steps
import FrontierMath.OeisA251758Factors

namespace FrontierMath.A251758

private theorem positive_prod {ps : List Nat}
    (hp : ∀ t ∈ ps, FactorPrime t) : 0 < ps.prod := by
  induction ps with
  | nil => decide
  | cons r rs ih =>
    have hr := (hp r (by simp)).1
    exact Nat.mul_pos (by omega) (ih fun t ht => hp t (by simp [ht]))

private theorem large_divisor_or_one {p : Nat} (ps : List Nat)
    (hp : ∀ t ∈ ps, p ≤ t ∧ FactorPrime t) (d : Nat) (hd : d ∣ ps.prod) :
    d = 1 ∨ p ≤ d := by
  induction ps generalizing d with
  | nil => exact .inl (Nat.eq_one_of_dvd_one hd)
  | cons r rs ih =>
    have ⟨hpr,hr⟩ := hp r (by simp)
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
    rcases hr.2 u hu with rfl | rfl
    · simpa using ih (fun t ht => hp t (by simp [ht])) v hv
    · have hpos := positive_prod (ps := rs) (fun t ht => (hp t (by simp [ht])).2)
      exact .inr (Nat.le_trans hpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_dvd_of_pos hv hpos)))

private theorem next_not_dvd {q : Nat} (hq : FactorPrime q) (ps : List Nat)
    (hp : ∀ t ∈ ps, FactorPrime t ∧ t < q) : ¬q ∣ ps.prod := by
  induction ps with
  | nil => intro hd; have := Nat.eq_one_of_dvd_one hd; have := hq.1; omega
  | cons r rs ih =>
    intro hd
    obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp hd
    have hud : u ∣ q := ⟨v,huv.symm⟩
    rcases hq.2 u hud with rfl | rfl
    · simp at huv
      exact ih (fun t ht => hp t (by simp [ht])) (huv ▸ hv)
    · have ⟨hr,hl⟩ := hp r (by simp)
      have := Nat.le_of_dvd (by have := hr.1; omega : 0 < r) hu
      omega

private theorem first_two {N p : Nat} (hN : 0 < N) (hp : 1 < p) (hd : p ∣ N)
    (hl : ∀ d, d ∣ N → d = 1 ∨ p ≤ d) :
    ∃ tail, divisorsList N = 1 :: p :: tail := by
  have hs := divisorsList_strict N
  have h1 := (mem_divisorsList hN).mpr (Nat.one_dvd N)
  have h2 := (mem_divisorsList hN).mpr hd
  cases h : divisorsList N with
  | nil => simp [h] at h1
  | cons x xs =>
    rw [h] at hs h1 h2
    have hxpos := Nat.pos_of_dvd_of_pos ((mem_divisorsList hN).mp
      (h ▸ List.mem_cons_self)) hN
    have hx : x = 1 := by
      rcases List.mem_cons.mp h1 with he | hm
      · exact he.symm
      · have := (List.pairwise_cons.mp hs).1 1 hm; omega
    subst x
    have hpin : p ∈ xs := (List.mem_cons.mp h2).resolve_left (by omega)
    cases xs with
    | nil => simp at hpin
    | cons y tail =>
      have hymem : y ∈ divisorsList N := h ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have hl' := hl y ((mem_divisorsList hN).mp hymem)
      have h1y := (List.pairwise_cons.mp hs).1 y List.mem_cons_self
      have hy : y = p := by
        rcases List.mem_cons.mp hpin with he | hm
        · exact he.symm
        · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 p hm; omega
      exact ⟨tail, by rw [hy]⟩

private theorem squarefree_factorProduct (ps : List Nat) :
    factorProduct (ps.map fun p => (p,1)) = ps.prod := by
  induction ps <;> simp [factorProduct, *]

private theorem squarefree_divisor_sum (ps : List Nat) (hs : ps.Pairwise (· < ·))
    (hp : ∀ t ∈ ps, FactorPrime t) :
    (divisorsList ps.prod).sum = (ps.map (·+1)).prod := by
  let fs := ps.map fun t => (t,1)
  have hg : GoodFactors fs := GoodFactors.of_primes
    (by simpa [fs, List.map_map, Function.comp_def] using hs)
    (by intro f hf; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf; exact ⟨hp r hr, Nat.zero_lt_one⟩)
  have perm : (divisorsList ps.prod).Perm (factorDivisors fs) := by
    apply (List.perm_ext_iff_of_nodup
      (List.Pairwise.imp (fun h => Nat.ne_of_lt h) (divisorsList_strict _))
      hg.nodup_factorDivisors).mpr
    intro d
    rw [mem_divisorsList (positive_prod hp), hg.mem_factorDivisors, squarefree_factorProduct]
  exact perm.sum_nat.trans (squarefree_enum_sum ps)

private theorem reciprocal_sum_scaled {p q N : Nat}
    (hp : 0 < p) (hq : 0 < q) (hn : 0 < N) (ds : List Nat)
    (hd : ∀ d ∈ ds, d ∣ N) :
    (ds.map (fun d => reciprocalProduct p (q*d))).sum * (↑(p*q*N) : Rat) =
      (↑((ds.map (N/·)).sum) : Rat) := by
  induction ds with
  | nil => simp [Rat.zero_mul]
  | cons d ds ih =>
    have hdiv := hd d (by simp)
    have hdpos := Nat.pos_of_dvd_of_pos hdiv hn
    have hscale : reciprocalProduct p (q*d) * (↑(p*q*N) : Rat) = (↑(N/d) : Rat) := by
      have hh : p*q*N = (p*(q*d))*(N/d) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_div_cancel' hdiv]
      have hz : (↑(p*(q*d)) : Rat) ≠ 0 :=
        Ne.symm (Rat.ne_of_lt (Rat.natCast_lt_natCast.mpr (Nat.mul_pos hp (Nat.mul_pos hq hdpos))))
      rw [hh, Rat.natCast_mul]
      unfold reciprocalProduct
      rw [← Rat.natCast_mul, ← Rat.mul_assoc, Rat.div_mul_cancel hz, Rat.one_mul]
    simp only [List.map_cons, List.sum_cons, Rat.add_mul, Rat.natCast_add]
    rw [hscale, ih (fun z hz => hd z (by simp [hz]))]

private theorem total_insertion_weight {p q N : Nat} (hp : 0 < p) (hq : 0 < q)
    (hN : 0 < N) (heuler : p*(divisorsList N).sum ≤ q*N) :
    ((divisorsList N).map (fun d => reciprocalProduct p (q*d))).sum ≤ reciprocalProduct p p := by
  have hs := reciprocal_sum_scaled hp hq hN (divisorsList N)
    (fun _ h => (mem_divisorsList hN).mp h)
  have hcompl : ((divisorsList N).map (N/·)).sum = (divisorsList N).sum := by
    exact (List.sum_reverse_nat _).symm.trans (congrArg List.sum (divisorsList_complement_reverse hN))
  rw [hcompl] at hs
  let D : Rat := (↑(p*q*N) : Rat) * p
  have hpR : 0 < (p : Rat) := Rat.natCast_lt_natCast.mpr hp
  have hpos : 0 < D := Rat.mul_pos
    (Rat.natCast_lt_natCast.mpr (Nat.mul_pos (Nat.mul_pos hp hq) hN)) hpR
  apply Rat.le_of_mul_le_mul_right (c := D) ?_ hpos
  have hh : D = ((p : Rat)*p) * (↑(q*N) : Rat) := by
    change _ * _ = _ * _
    simp only [Rat.natCast_mul]
    rw [Rat.mul_comm _ (p : Rat)]
    simp [Rat.mul_assoc]
  change _ * ((↑(p*q*N) : Rat) * p) ≤ _
  rw [← Rat.mul_assoc, hs, hh]
  unfold reciprocalProduct
  rw [← Rat.mul_assoc, Rat.div_mul_cancel (Ne.symm (Rat.ne_of_lt (Rat.mul_pos hpR hpR))), Rat.one_mul]
  rw [← Rat.natCast_mul, Nat.mul_comm]
  exact Rat.natCast_le_natCast.mpr heuler

private theorem mem_foldInsert (ys tail : List Nat) (d : Nat) :
    d ∈ ys.foldr insertSorted tail ↔ d ∈ ys ∨ d ∈ tail := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp [mem_insertSorted, ih, or_assoc]

private theorem insert_many {p : Nat} (hp : 0 < p) (ys tail : List Nat)
    (habove : ∀ y ∈ ys, p < y)
    (hys : ys.Nodup) (ht : (p :: tail).Pairwise (· < ·))
    (hdis : ∀ y ∈ ys, y ∉ tail) :
    (p :: ys.foldr insertSorted tail).Pairwise (· < ·) ∧
    adjacentReciprocal (p :: ys.foldr insertSorted tail) ≤
      adjacentReciprocal (p :: tail) + (ys.map (reciprocalProduct p)).sum := by
  induction ys with
  | nil => simpa [Rat.add_zero] using ht
  | cons y ys ih =>
    have ⟨hyfresh, hnodup⟩ := List.nodup_cons.mp hys
    have ⟨hs,hb⟩ := ih (fun w hw => habove w (by simp [hw])) hnodup
      (fun w hw => hdis w (by simp [hw]))
    let r := ys.foldr insertSorted tail
    have hfresh : y ∉ r := fun h => ((mem_foldInsert ys tail y).mp h).elim hyfresh (hdis y (by simp))
    have hpy := habove y (by simp)
    refine ⟨List.pairwise_cons.mpr ⟨?_, insertSorted_strict (List.pairwise_cons.mp hs).2 hfresh⟩, ?_⟩
    · intro z hz
      rcases mem_insertSorted.mp hz with rfl | hm
      · exact hpy
      · exact (List.pairwise_cons.mp hs).1 z hm
    · have hnew := (adjacentReciprocal_insert_bounds hp r (Nat.le_refl _) hpy hs hfresh).2
      apply Rat.le_trans hnew
      calc
        _ ≤ (adjacentReciprocal (p :: tail) + (ys.map (reciprocalProduct p)).sum)
              + reciprocalProduct p y := Rat.add_le_add_right.mpr hb
        _ = _ := by simp only [List.map_cons, List.sum_cons, Rat.add_assoc]; rw [Rat.add_comm _ (reciprocalProduct p y)]

private theorem divisor_union {q N d : Nat} (hq : FactorPrime q) (hN : 0 < N) :
    d ∈ divisorsList (N*q) ↔
      d ∈ divisorsList N ∨ d ∈ (divisorsList N).map (q*·) := by
  have hqpos := Nat.lt_trans Nat.zero_lt_one hq.1
  simp only [mem_divisorsList (Nat.mul_pos hN hqpos), List.mem_map, mem_divisorsList hN]
  constructor
  · intro hd
    obtain ⟨v,u,hv,hu,rfl⟩ := Nat.dvd_mul.mp hd
    rcases hq.2 u hu with rfl | rfl
    · exact .inl (by simpa using hv)
    · exact .inr ⟨v,hv,Nat.mul_comm ..⟩
  · rintro (hd | ⟨v,hv,rfl⟩)
    · exact Nat.dvd_trans hd (Nat.dvd_mul_right ..)
    · rw [Nat.mul_comm q v]
      exact Nat.mul_dvd_mul hv (Nat.dvd_refl q)

/-- For a product of increasing distinct primes starting at p, adjoining a
larger prime q raises the normalized consecutive-divisor sum by at most 1/p². -/
theorem prefix_reciprocal_step {p q : Nat} (ps : List Nat)
    (hs : (p :: ps).Pairwise (· < ·)) (hps : ∀ t ∈ p :: ps, FactorPrime t)
    (hq : FactorPrime q) (hbelow : ∀ t ∈ p :: ps, t < q) :
    adjacentReciprocal (divisorsList ((p :: ps).prod * q)) ≤
      adjacentReciprocal (divisorsList (p :: ps).prod) + reciprocalProduct p p := by
  let N := (p :: ps).prod
  let ds := divisorsList N
  let ys := ds.map (q*·)
  have hp := hps p (by simp)
  have hN : 0 < N := positive_prod hps
  have hpq := hbelow p (by simp)
  have hlow : ∀ t ∈ p :: ps, p ≤ t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 _ h)
  have hfree : ¬q ∣ N := next_not_dvd hq _ (fun t ht => ⟨hps t ht, hbelow t ht⟩)
  obtain ⟨tail, hhead⟩ := first_two hN hp.1 (Nat.dvd_mul_right p ps.prod)
    (large_divisor_or_one _ (fun t ht => ⟨hlow t ht, hps t ht⟩))
  have hdstrict := divisorsList_strict N
  have hhead' : ds = 1 :: p :: tail := hhead
  have htailstrict : (p :: tail).Pairwise (· < ·) := (List.pairwise_cons.mp (hhead ▸ hdstrict)).2
  have hyabove : ∀ y ∈ ys, p < y := by
    intro y hy
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    have dpos := Nat.pos_of_dvd_of_pos ((mem_divisorsList hN).mp hd) hN
    exact Nat.lt_of_lt_of_le hpq (Nat.le_mul_of_pos_right _ dpos)
  have hys : ys.Nodup := List.pairwise_map.mpr <|
    hdstrict.imp (fun h => Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left h (by have := hq.1; omega)))
  have hdis : ∀ y ∈ ys, y ∉ tail := by
    intro y hy hyt
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hy
    have hdiv : q*d ∈ divisorsList N := by rw [hhead]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hyt)
    exact hfree (Nat.dvd_trans (Nat.dvd_mul_right _ _) ((mem_divisorsList hN).mp hdiv))
  have ⟨hstrict,hcost⟩ := insert_many (Nat.lt_trans Nat.zero_lt_one hp.1) ys tail hyabove hys htailstrict hdis
  let merged := ys.foldr insertSorted tail
  have hnew : divisorsList (N*q) = 1 :: p :: merged := by
    apply sorted_eq_of_mem (divisorsList_strict _) (List.pairwise_cons.mpr ⟨?_, hstrict⟩)
    · intro d
      rw [divisor_union hq hN]
      change d ∈ ds ∨ d ∈ ys ↔ _
      rw [hhead']
      simp only [List.mem_cons, mem_foldInsert]
      simp only [or_assoc, or_comm, or_left_comm]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact hp.1
      · exact Nat.lt_trans hp.1 ((List.pairwise_cons.mp hstrict).1 _ hm)
  have hsum : p*ds.sum ≤ q*N := by
    have he := euler_product_step (a := p) (b := q) (Nat.le_of_lt hpq) hs
      (fun t ht => ⟨hlow t ht, hbelow t ht⟩)
    simpa only [ds, N, squarefree_divisor_sum _ hs hps] using he
  have hw := total_insertion_weight (Nat.lt_trans Nat.zero_lt_one hp.1)
    (Nat.lt_trans Nat.zero_lt_one hq.1) hN hsum
  change adjacentReciprocal (divisorsList (N*q)) ≤ adjacentReciprocal ds + _
  rw [hnew, hhead']
  simp only [adjacentReciprocal]
  change reciprocalProduct 1 p + adjacentReciprocal (p :: merged) ≤ _
  calc
    _ ≤ reciprocalProduct 1 p + (adjacentReciprocal (p :: tail) +
        (ys.map (reciprocalProduct p)).sum) := Rat.add_le_add_left.mpr hcost
    _ = reciprocalProduct 1 p + adjacentReciprocal (p :: tail) +
        (ys.map (reciprocalProduct p)).sum := (Rat.add_assoc ..).symm
    _ ≤ _ := Rat.add_le_add_left.mpr (by simpa [ys, ds, List.map_map, Function.comp_def] using hw)

end FrontierMath.A251758
