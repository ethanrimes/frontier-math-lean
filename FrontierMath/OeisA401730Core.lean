import Std

namespace FrontierMath.OeisA401730

/-- The smallest integer that occurs in A401730 and is missing from A401732. -/
def bound : Nat := 50726876775575

namespace Certificate

local notation "ℕ" => Nat

/-- Product, radical, reciprocal numerator, and additive value for a candidate. -/
structure Stats where
  value : ℕ
  rad : ℕ
  num : ℕ
  add : ℕ
deriving DecidableEq

/-- Common entries in increasing order below the first difference. -/
def common : List ℕ := [1, 2, 10, 15, 225, 5005, 25050025, 4340324450, 125375375125]

/-- Divisibility can only give equality, and equality certifies a common entry. -/
abbrev Stats.Valid (s : Stats) : Prop :=
  (s.num ≤ s.add ∨ ¬ s.add ∣ s.num) ∧ (s.num = s.add → s.value ∈ common)

def emptyStats : Stats := ⟨1, 1, 0, 0⟩

def nextStats (s : Stats) (p e w : ℕ) : Stats :=
  if e = 0 then s
  else ⟨s.value * p ^ e, s.rad * p, s.num * p + e * s.rad, s.add + e*w⟩

def primeWeights : List (ℕ × ℕ) :=
  [(2, 1), (19, 510510), (23, 9699690), (29, 223092870),
   (43, 304250263527210), (41, 7420738134810), (37, 200560490130), (31, 6469693230),
   (17, 30030), (13, 2310), (11, 210), (7, 30),
   (5, 6), (3, 2)]

def primeList : List ℕ := primeWeights.map Prod.fst

def build (l : List (ℕ × ℕ)) (e : ℕ → ℕ) (s : Stats) : Stats :=
  l.foldl (fun a pw => nextStats a pw.1 (e pw.1) pw.2) s

/-- Number of successive exponents whose partial products are below the bound,
starting at exponent zero and testing at most the supplied number. -/
private def eligibleExponents (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, value =>
    if value < bound then eligibleExponents p fuel (value * p) + 1 else 0

private theorem lt_eligibleExponents {p e fuel value : ℕ} (hp : 0 < p)
    (he : e < fuel) (hv : value * p ^ e < bound) :
    e < eligibleExponents p fuel value := by
  induction fuel generalizing e value with
  | zero => omega
  | succ fuel ih =>
    have hvalue : value < bound :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)) hv
    rw [eligibleExponents, if_pos hvalue]
    cases e with
    | zero => omega
    | succ e =>
      have he' : e < fuel := Nat.lt_of_succ_lt_succ he
      have hv' : value * p * p ^ e < bound := by
        simpa [Nat.pow_succ', Nat.mul_assoc] using hv
      exact Nat.succ_lt_succ (ih he' hv')

/-- Test the positive exponents on a fixed support, discarding products at or above the bound. -/
private def checkBelow : List (ℕ × ℕ) → Stats → Bool
  | [], s => decide s.Valid
  | (p,w) :: l, s =>
    ((List.range (eligibleExponents p p s.value)).filter (fun e => e != 0)).all fun e =>
      checkBelow l (nextStats s p e w)

private theorem nextStats_le (s : Stats) (p e w : ℕ) (hp : 0 < p) :
    s.value ≤ (nextStats s p e w).value := by
  unfold nextStats
  split
  · exact Nat.le_refl _
  · exact Nat.le_mul_of_pos_right s.value (Nat.pow_pos hp)

private theorem build_le (l : List (ℕ × ℕ)) (e : ℕ → ℕ) (s : Stats)
    (hp : ∀ x ∈ l, 0 < x.1) : s.value ≤ (build l e s).value := by
  induction l generalizing s with
  | nil => exact Nat.le_refl _
  | cons pw l ih =>
    exact Nat.le_trans (nextStats_le s pw.1 (e pw.1) pw.2 (hp pw (by simp)))
      (ih _ fun x hx => hp x (by simp [hx]))

private theorem checkBelow_sound_core (l : List (ℕ × ℕ)) (e : ℕ → ℕ) (s : Stats)
    (hpe : ∀ x ∈ l, 0 < e x.1 ∧ e x.1 < x.1)
    (hs : (build l e s).value < bound) (hc : checkBelow l s = true) :
    (build l e s).Valid := by
  induction l generalizing s with
  | nil => exact of_decide_eq_true hc
  | cons pw l ih =>
    obtain ⟨p,w⟩ := pw
    let t := nextStats s p (e p) w
    have hl : ∀ x ∈ l, 0 < e x.1 ∧ e x.1 < x.1 := fun x hx => hpe x (by simp [hx])
    have ht : t.value < bound := Nat.lt_of_le_of_lt (build_le l e t fun x hx => Nat.lt_trans (hl x hx).1 (hl x hx).2) hs
    have hp := hpe (p,w) (by simp)
    have hfit : e p < eligibleExponents p p s.value := by
      apply lt_eligibleExponents (Nat.lt_trans hp.1 hp.2) hp.2
      simpa only [t, nextStats, if_neg (Nat.ne_of_gt hp.1)] using ht
    have he : e p ∈ (List.range (eligibleExponents p p s.value)).filter (fun e => e != 0) := by
      simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq]
      exact ⟨hfit, Nat.ne_of_gt hp.1⟩
    have hct : checkBelow l t = true := List.all_eq_true.mp hc (e p) he
    exact ih t hl hs hct

private def supports : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => [[]]
  | pw :: l => let sub := supports l; sub ++ sub.map (pw :: ·)

private theorem filter_mem_supports (l : List (ℕ × ℕ)) (e : ℕ → ℕ) :
    l.filter (fun x => e x.1 != 0) ∈ supports l := by
  induction l with
  | nil => simp [supports]
  | cons pw l ih =>
    cases h : (e pw.1 != 0) <;> simp [supports, h, ih]

private theorem build_filter (l : List (ℕ × ℕ)) (e : ℕ → ℕ) (s : Stats) :
    build (l.filter (fun x => e x.1 != 0)) e s = build l e s := by
  induction l generalizing s with
  | nil => rfl
  | cons pw l ih =>
    by_cases h : e pw.1 = 0
    · simpa [List.filter_cons, h, build, nextStats] using ih s
    · simpa [List.filter_cons, h, build, nextStats] using
        ih (nextStats s pw.1 (e pw.1) pw.2)

private theorem supportBounds (l : List (ℕ × ℕ)) (e : ℕ → ℕ) (s : Stats) (k : ℕ)
    (he : ∀ x ∈ l, 0 < e x.1 ∧ e x.1 < x.1) (hs : s.num ≤ k * s.rad) :
    let t := build l e s
    t.rad = s.rad * (l.map Prod.fst).prod ∧
    s.add + (l.map Prod.snd).sum ≤ t.add ∧
    t.num ≤ (k + l.length) * t.rad := by
  induction l generalizing s k with
  | nil => exact ⟨by simp [build], by simp [build], by simpa [build] using hs⟩
  | cons pw l ih =>
    have hpe := he pw (by simp)
    have he0 := Nat.ne_of_gt hpe.1
    have ht : (nextStats s pw.1 (e pw.1) pw.2).num ≤
        (k + 1) * (nextStats s pw.1 (e pw.1) pw.2).rad := by
      simp only [nextStats, if_neg he0]
      calc
        s.num * pw.1 + e pw.1 * s.rad ≤ (k * s.rad) * pw.1 + pw.1 * s.rad :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ (Nat.le_of_lt hpe.2))
        _ = (k + 1) * (s.rad * pw.1) := by
          simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          rw [Nat.mul_comm pw.1 s.rad]
    have h := ih _ (k + 1) (fun x hx => he x (by simp [hx])) ht
    simp only [build, List.foldl_cons, List.map_cons, List.prod_cons, List.sum_cons,
      List.length_cons] at h ⊢
    refine ⟨?_, ?_, ?_⟩
    · simpa only [nextStats, if_neg he0, Nat.mul_assoc] using h.1
    · have hcoe : pw.2 ≤ e pw.1 * pw.2 :=
        Nat.le_mul_of_pos_left _ hpe.1
      have hsum := h.2.1
      have hadd : (nextStats s pw.1 (e pw.1) pw.2).add = s.add + e pw.1 * pw.2 := by
        simp only [nextStats, if_neg he0]
      rw [hadd] at hsum
      have ha : s.add + (pw.2 + (List.map Prod.snd l).sum) ≤
          (s.add + e pw.1 * pw.2) + (List.map Prod.snd l).sum := by omega
      exact Nat.le_trans ha hsum
    · have hk : k + 1 + l.length = k + (l.length + 1) := by omega
      simpa only [hk] using h.2.2

private def checkSupport (l : List (ℕ × ℕ)) : Bool :=
  if l.length * (l.map Prod.fst).prod < (l.map Prod.snd).sum then true
  else checkBelow l emptyStats

private theorem checkSupport_sound (l : List (ℕ × ℕ)) (e : ℕ → ℕ)
    (he : ∀ x ∈ l, 0 < e x.1 ∧ e x.1 < x.1)
    (hv : (build l e emptyStats).value < bound) (hc : checkSupport l = true) :
    (build l e emptyStats).Valid := by
  by_cases h : l.length * (l.map Prod.fst).prod < (l.map Prod.snd).sum
  · let t := build l e emptyStats
    have hb := supportBounds l e emptyStats 0 he (by decide)
    have hrd : t.rad = (l.map Prod.fst).prod := by
      simpa [t, emptyStats] using hb.1
    have hN : t.num ≤ l.length * (l.map Prod.fst).prod := by
      simpa only [Nat.zero_add, ← hrd] using hb.2.2
    have hD : (l.map Prod.snd).sum ≤ t.add := by
      simpa [t, emptyStats] using hb.2.1
    have hlt : t.num < t.add := Nat.lt_of_le_of_lt hN (Nat.lt_of_lt_of_le h hD)
    exact ⟨Or.inl (Nat.le_of_lt hlt), fun heq => False.elim (Nat.ne_of_lt hlt heq)⟩
  · exact checkBelow_sound_core l e emptyStats he hv (by simpa [checkSupport, h] using hc)

def checkWith (head rest : List (ℕ × ℕ)) : Bool :=
  (supports rest).all fun tail => checkSupport (head ++ tail)

private theorem checkWith_cons (head : List (ℕ × ℕ)) (pw : ℕ × ℕ)
    (rest : List (ℕ × ℕ)) :
    checkWith head (pw :: rest) =
      (checkWith head rest && checkWith (head ++ [pw]) rest) := by
  simp [checkWith, supports, List.all_append, List.all_map, Function.comp_def, List.append_assoc]

theorem checkWith_join (head : List (ℕ × ℕ)) (pw : ℕ × ℕ)
    (rest : List (ℕ × ℕ)) (h0 : checkWith head rest = true)
    (h1 : checkWith (head ++ [pw]) rest = true) : checkWith head (pw :: rest) = true := by
  simp only [checkWith_cons, h0, h1, Bool.and_self]

/-- Every exponent assignment with product below the bound satisfies the certificate. -/
theorem checkBelow_sound_of (certificate : checkWith [] primeWeights = true) (e : ℕ → ℕ)
    (hpe : ∀ x ∈ primeWeights, 0 < x.1 ∧ e x.1 < x.1)
    (hs : (build primeWeights e emptyStats).value < bound) :
    (build primeWeights e emptyStats).Valid := by
  let l := primeWeights.filter (fun x => e x.1 != 0)
  have hmem := filter_mem_supports primeWeights e
  have hall : (supports primeWeights).all checkSupport = true := by
    simpa only [checkWith, List.nil_append] using certificate
  have hc := List.all_eq_true.mp hall l hmem
  have hb := build_filter primeWeights e emptyStats
  rw [← hb]
  apply checkSupport_sound _ _ _ (by rw [hb]; exact hs) hc
  intro x hx
  have hx' : x ∈ primeWeights ∧ e x.1 ≠ 0 := by
    simpa only [l, List.mem_filter, bne_iff_ne, ne_eq] using hx
  exact ⟨Nat.pos_iff_ne_zero.mpr hx'.2, (hpe x hx'.1).2⟩

end Certificate

end FrontierMath.OeisA401730
