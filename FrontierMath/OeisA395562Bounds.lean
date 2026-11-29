import Std

/-! Integer floor-root comparisons for the five unbounded tails in A395562. -/
namespace FrontierMath.OeisA395562

private structure Cutoff where
  threshold : Nat
  period : Nat
  lead : Nat
  multiplier : Nat
  logDegree : Nat
  terms : List (Nat × Nat)

private def scaleDegree (p k : Nat) : Nat := (p + k - 1) / k

private def weighted (terms : List (Nat × Nat)) (f : Nat → Nat) : Nat :=
  (terms.map fun (k, w) => w * f k).sum

/-- A binary search proposes the floor root. Each bound on its output
    is checked separately, so the proof need not trust the search. -/
private def guess (d x : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid^d ≤ x then guess d x fuel mid hi else guess d x fuel lo mid

private def floorGuess (d exponent : Nat) : Nat :=
  guess d (2^exponent) (exponent + 1) 0 (2^(exponent / d + 1))

private def ceilingGuess (d exponent : Nat) : Nat :=
  let g := floorGuess d exponent
  if g^d = 2^exponent then g else g + 1

private def termOK (c : Cutoff) (k : Nat) : Prop :=
  0 < k ∧ c.period ≤ scaleDegree c.period k * k ∧
    scaleDegree c.period k ≤ c.period / c.lead

private instance (c : Cutoff) (k : Nat) : Decidable (termOK c k) := by
  unfold termOK
  infer_instance

private def setupOK (c : Cutoff) : Prop :=
  0 < c.period ∧ 0 < c.lead ∧ c.period / c.lead * c.lead = c.period ∧
    c.period ≤ c.threshold + 1 ∧ termOK c c.logDegree ∧
    scaleDegree c.period c.logDegree + 1 ≤ c.period / c.lead ∧
    c.terms.all (fun term => decide (termOK c term.1)) = true

private instance (c : Cutoff) : Decidable (setupOK c) := by
  unfold setupOK
  infer_instance

private def anchorOK (c : Cutoff) (s : Fin c.period) : Prop :=
  let base := c.threshold + s.val
  let lo := floorGuess c.lead base
  let hi := fun k => ceilingGuess k (base + 1)
  lo^c.lead ≤ 2^base ∧
    2^(base + 1) ≤ (hi c.logDegree)^c.logDegree ∧
    c.terms.all (fun term => decide (2^(base + 1) ≤ (hi term.1)^term.1)) = true ∧
    weighted c.terms hi + (base + 1) * hi c.logDegree < c.multiplier * (lo - 1)

private instance (c : Cutoff) (s : Fin c.period) : Decidable (anchorOK c s) := by
  unfold anchorOK
  infer_instance

private theorem grow_log {base p t : Nat} (h : p ≤ base) :
    base + p * t ≤ base * 2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hbase : base ≤ base * 2^t :=
      Nat.le_trans (by simp : base ≤ base * 2^0)
        (Nat.mul_le_mul_left base (Nat.pow_le_pow_right (by decide) (Nat.zero_le _)))
    rw [Nat.mul_succ, Nat.pow_succ, ← Nat.mul_assoc]
    omega

private theorem bound_lower {x n base p q t j lo : Nat} (hn : n = base + p*t)
    (dx : 2^n ≤ x) (hp : q*j = p) (loPower : lo^j ≤ 2^base)
    (rootPower : x < (loRoot + 1)^j) :
    lo * 2^(q*t) ≤ loRoot := by
  have scale : (2^(q*t))^j = 2^(p*t) := by
    rw [← Nat.pow_mul]
    congr 1
    rw [Nat.mul_right_comm, hp]
  have extend : (lo * 2^(q*t))^j ≤ x := by
    rw [Nat.mul_pow, scale]
    exact Nat.le_trans (Nat.mul_le_mul_right _ loPower) (by simpa [hn, Nat.pow_add] using dx)
  by_cases h : lo * 2^(q*t) ≤ loRoot
  · exact h
  · have hle : loRoot + 1 ≤ lo * 2^(q*t) := by omega
    have contradiction := Nat.le_trans (Nat.pow_le_pow_left hle j) extend
    omega

private theorem bound_upper {x n base p b t k hi : Nat} (hn : n = base + p*t)
    (dx : x < 2^(n+1)) (hp : p ≤ b*k) (hiPower : 2^(base+1) ≤ hi^k)
    (rootPower : hiRoot^k ≤ x) :
    hiRoot ≤ hi * 2^(b*t) := by
  have scale : (2^(b*t))^k = 2^((b*k)*t) := by
    rw [← Nat.pow_mul, Nat.mul_right_comm b]
  have exponent : p*t ≤ (b*k)*t := Nat.mul_le_mul_right t hp
  have xlt : x < (hi * 2^(b*t))^k := by
    rw [Nat.mul_pow, scale]
    apply Nat.lt_of_lt_of_le dx
    rw [hn, show base + p*t + 1 = (base+1) + p*t by omega, Nat.pow_add]
    exact Nat.mul_le_mul hiPower (Nat.pow_le_pow_right (by decide) exponent)
  by_cases h : hiRoot ≤ hi * 2^(b*t)
  · exact h
  · have hle : hi * 2^(b*t) ≤ hiRoot := by omega
    have contradiction := Nat.le_trans (Nat.pow_le_pow_left hle k) rootPower
    omega

private theorem weighted_mono {terms : List (Nat × Nat)} {f g : Nat → Nat}
    (h : ∀ term ∈ terms, f term.1 ≤ g term.1) : weighted terms f ≤ weighted terms g := by
  induction terms with
  | nil => exact Nat.le_refl _
  | cons term terms ih =>
    simp only [weighted, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h term (by simp)))
      (ih (fun item hi => h item (by simp [hi])))

private theorem weighted_scale (terms : List (Nat × Nat)) (f : Nat → Nat) (factor : Nat) :
    weighted terms (fun k => f k * factor) = weighted terms f * factor := by
  induction terms with
  | nil => simp [weighted]
  | cons _ _ ih =>
    simpa only [weighted, List.map_cons, List.sum_cons, Nat.add_mul, ← Nat.mul_assoc]
      using congrArg (fun a => _ + a) ih

/-- A finite list of strict inequalities at the dyadic anchors propagates
    to all greater values through a common power-of-two factor. -/
private theorem cutoff (c : Cutoff) (good : setupOK c)
    (anchors : ∀ s, anchorOK c s) {x n : Nat} {root : Nat → Nat}
    (hn : c.threshold ≤ n) (loX : 2^n ≤ x) (hiX : x < 2^(n+1))
    (hroot : ∀ k, 0 < k → root k ^ k ≤ x ∧ x < (root k + 1)^k) :
    weighted c.terms root + (n+1) * root c.logDegree <
      c.multiplier * (root c.lead - 1) := by
  obtain ⟨pPos, jPos, qEq, pSmall, logGood, logSpare, termGood⟩ := good
  let t := (n - c.threshold) / c.period
  let s : Fin c.period := ⟨(n - c.threshold) % c.period, Nat.mod_lt _ pPos⟩
  let base := c.threshold + s.val
  let q := c.period / c.lead
  let lo := floorGuess c.lead base
  let hi := fun k => ceilingGuess k (base+1)
  let factor := 2^(q*t)
  have factorPos : 0 < factor := Nat.pow_pos (by decide)
  have eq : n = base + c.period*t := by
    have division : s.val + c.period*t = n - c.threshold := Nat.mod_add_div _ _
    dsimp [base]
    omega
  have pBase : c.period ≤ base+1 := by dsimp [base]; omega
  have logLe : n+1 ≤ (base+1) * 2^t := by
    rw [eq, show base + c.period*t + 1 = (base+1) + c.period*t by omega]
    exact grow_log pBase
  obtain ⟨loPower, logPower, termsPower, anchor⟩ := anchors s
  have lower : lo * factor ≤ root c.lead :=
    bound_lower eq loX qEq loPower (hroot _ jPos).2
  have upper {k : Nat} (ok : termOK c k) (power : 2^(base+1) ≤ hi k ^ k) :
      root k ≤ hi k * 2^(scaleDegree c.period k*t) :=
    bound_upper eq hiX ok.2.1 power (hroot _ ok.1).1
  have upTerms : weighted c.terms root ≤ weighted c.terms hi * factor := by
    rw [← weighted_scale]
    apply weighted_mono
    intro term mem
    have ok := of_decide_eq_true (List.all_eq_true.mp termGood term mem)
    have power := of_decide_eq_true (List.all_eq_true.mp termsPower term mem)
    refine Nat.le_trans (upper ok power) (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right t ok.2.2)
  have upperLog : (n+1) * root c.logDegree ≤ (base+1) * hi c.logDegree * factor := by
    have scale : 2^t * 2^(scaleDegree c.period c.logDegree*t) ≤ factor := by
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have cmp := Nat.mul_le_mul_right t logSpare
      rw [Nat.add_mul, Nat.one_mul] at cmp
      change t + scaleDegree c.period c.logDegree * t ≤ q * t
      rw [Nat.add_comm t]
      exact cmp
    have mul := Nat.mul_le_mul logLe (upper logGood logPower)
    refine Nat.le_trans mul ?_
    rw [show (base+1) * 2^t * (hi c.logDegree * 2^(scaleDegree c.period c.logDegree*t)) =
      (base+1) * hi c.logDegree * (2^t * 2^(scaleDegree c.period c.logDegree*t)) by ac_rfl]
    exact Nat.mul_le_mul_left _ scale
  have lowerAdjusted : (lo - 1) * factor ≤ root c.lead - 1 := by
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  calc
    _ ≤ weighted c.terms hi * factor + ((base+1) * hi c.logDegree) * factor :=
      Nat.add_le_add upTerms upperLog
    _ = (weighted c.terms hi + (base+1) * hi c.logDegree) * factor := (Nat.add_mul _ _ _).symm
    _ < (c.multiplier * (lo - 1)) * factor :=
      Nat.mul_lt_mul_of_pos_right anchor factorPos
    _ = c.multiplier * ((lo - 1) * factor) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ lowerAdjusted

private def exactlySix : Cutoff := ⟨48, 10, 5, 1, 64, [(6, 2), (10, 1), (15, 1)]⟩

private def odd : Cutoff := ⟨42, 6, 2, 1, 3, []⟩
private def evenNotThree : Cutoff := ⟨36, 6, 3, 1, 7, [(6, 1), (4, 1), (5, 1)]⟩
private def twelve : Cutoff := ⟨42, 8, 4, 1, 11, [(5, 1), (7, 1)]⟩
private def thirtyNotFour : Cutoff := ⟨54, 12, 6, 2, 19, [(7, 1), (11, 1), (13, 1), (17, 1)]⟩
private def sixNotFourOrFive : Cutoff :=
  ⟨72, 10, 5, 1, 13, [(6, 2), (7, 1), (9, 1), (10, 1), (11, 1), (15, 1)]⟩

/-- Floor-root specification for a nonnegative integer. -/
def IsFloorRoot (x : Nat) (root : Nat → Nat) : Prop :=
  ∀ k, 0 < k → root k ^ k ≤ x ∧ x < (root k + 1)^k

private theorem positive_of_log2 {th x : Nat} (thPos : 0 < th) (hn : th ≤ x.log2) : x ≠ 0 := by
  intro xZero
  subst x
  have logZero : (0 : Nat).log2 = 0 := by decide
  omega

/-- For maximal exponent six the exact roots have no remaining tail. -/
theorem exponent_six_root_bound {x : Nat} {root : Nat → Nat}
    (hn : 48 ≤ x.log2) (hroot : IsFloorRoot x root) :
    2 * root 6 + root 10 + root 15 < root 5 - 1 := by
  have positive : x ≠ 0 := positive_of_log2 (by decide) hn
  have bound : 2 * root 6 + root 10 + root 15 + (x.log2 + 1) * root 64 < root 5 - 1 := by
    simpa [exactlySix, weighted, Nat.add_assoc] using
      cutoff exactlySix (by decide) (by decide) hn (Nat.log2_self_le positive) Nat.lt_log2_self hroot
  omega

theorem odd_root_bound {x : Nat} {root : Nat → Nat}
    (hn : 42 ≤ x.log2) (hroot : IsFloorRoot x root) :
    (x.log2 + 1) * root 3 < root 2 - 1 := by
  have positive : x ≠ 0 := positive_of_log2 (by decide) hn
  simpa [odd, weighted] using
    cutoff odd (by decide) (by decide) hn (Nat.log2_self_le positive) Nat.lt_log2_self hroot

theorem even_not_three_root_bound {x : Nat} {root : Nat → Nat}
    (hn : 36 ≤ x.log2) (hroot : IsFloorRoot x root) :
    root 6 + root 4 + root 5 + (x.log2 + 1) * root 7 < root 3 - 1 := by
  have positive : x ≠ 0 := positive_of_log2 (by decide) hn
  simpa [evenNotThree, weighted, Nat.add_assoc] using
    cutoff evenNotThree (by decide) (by decide) hn (Nat.log2_self_le positive) Nat.lt_log2_self hroot

theorem twelve_root_bound {x : Nat} {root : Nat → Nat}
    (hn : 42 ≤ x.log2) (hroot : IsFloorRoot x root) :
    root 5 + root 7 + (x.log2 + 1) * root 11 < root 4 - 1 := by
  have positive : x ≠ 0 := positive_of_log2 (by decide) hn
  simpa [twelve, weighted] using
    cutoff twelve (by decide) (by decide) hn (Nat.log2_self_le positive) Nat.lt_log2_self hroot

theorem thirty_not_four_root_bound {x : Nat} {root : Nat → Nat}
    (hn : 54 ≤ x.log2) (hroot : IsFloorRoot x root) :
    root 7 + root 11 + root 13 + root 17 + (x.log2 + 1) * root 19 < 2 * (root 6 - 1) := by
  have positive : x ≠ 0 := positive_of_log2 (by decide) hn
  simpa [thirtyNotFour, weighted, Nat.add_assoc] using
    cutoff thirtyNotFour (by decide) (by decide) hn (Nat.log2_self_le positive) Nat.lt_log2_self hroot

theorem six_not_four_or_five_root_bound {x : Nat} {root : Nat → Nat}
    (hn : 72 ≤ x.log2) (hroot : IsFloorRoot x root) :
    2*root 6 + root 7 + root 9 + root 10 + root 11 + root 15 +
      (x.log2 + 1) * root 13 < root 5 - 1 := by
  have positive : x ≠ 0 := positive_of_log2 (by decide) hn
  simpa [sixNotFourOrFive, weighted, Nat.add_assoc] using
    cutoff sixNotFourOrFive (by decide) (by decide) hn (Nat.log2_self_le positive) Nat.lt_log2_self hroot

end FrontierMath.OeisA395562
