import Std

/-! Fixed points of the deletion-product digit sum, OEIS A088116 and A391636. -/
namespace FrontierMath.OeisA391636

/-- Decimal digits run from least to most significant. -/
def value : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * value ds

/-- The least significant digit contributes its product with the remaining
    number. Deleting any other digit leaves this digit as a units digit. -/
def deletionSum : List Nat → Nat
  | [] => 0
  | d :: ds => d * (value ds + ds.sum) + 10 * deletionSum ds

/-- One pair for each deletion position, including repeated digit values. -/
def deletions : List Nat → List (Nat × List Nat)
  | [] => []
  | d :: ds => (d, ds) :: (deletions ds).map (fun (e, rest) => (e, d :: rest))

private theorem deletion_digits (ds : List Nat) :
    (deletions ds).map Prod.fst = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [deletions, List.map_cons, List.map_map]
    calc
      _ = d :: (deletions ds).map Prod.fst := by
        rfl
      _ = d :: ds := congrArg (d :: ·) ih

private def deletedProduct (pair : Nat × List Nat) : Nat :=
  pair.1 * value pair.2

private theorem prepend_product (d : Nat) (pairs : List (Nat × List Nat)) :
    (pairs.map (fun (e, rest) => deletedProduct (e, d :: rest))).sum =
      d * (pairs.map Prod.fst).sum + 10 * (pairs.map deletedProduct).sum := by
  induction pairs with
  | nil => simp
  | cons pair pairs ih =>
    obtain ⟨e, rest⟩ := pair
    change deletedProduct (e, d :: rest) +
      (pairs.map (fun (e, rest) => deletedProduct (e, d :: rest))).sum = _
    rw [ih]
    simp only [List.map_cons, List.sum_cons, deletedProduct, value, Nat.mul_add]
    simp only [Nat.mul_left_comm, Nat.mul_comm]
    ac_rfl

/-- The recursive formula equals the sum over literal digit deletions. -/
theorem deletionSum_eq (ds : List Nat) :
    deletionSum ds = ((deletions ds).map deletedProduct).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [deletionSum, deletions, List.map_cons, List.sum_cons]
    rw [List.map_map]
    have mapped :
        List.map (deletedProduct ∘ fun (e, rest) => (e, d :: rest)) (deletions ds) =
          List.map (fun (e, rest) => deletedProduct (e, d :: rest)) (deletions ds) := by
      apply List.map_congr_left
      intro pair _
      cases pair
      rfl
    rw [mapped, prepend_product, deletion_digits, ← ih]
    simp [deletedProduct, Nat.mul_add, Nat.add_assoc]

private def weighted : List Nat → Nat → Nat
  | [], _ => 0
  | d :: ds, p => d * (p + 10 * ds.sum) + 10 * weighted ds (p + d)

private theorem weighted_eq (ds : List Nat) (p : Nat) :
    weighted ds p = p * value ds + 10 * deletionSum ds := by
  induction ds generalizing p with
  | nil => simp [value, weighted, deletionSum]
  | cons d ds ih =>
    simp only [weighted, deletionSum, value, ih, Nat.mul_add, Nat.add_mul]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    ac_rfl

private theorem sum_append_singleton (xs : List Nat) (l : Nat) :
    (xs ++ [l]).sum = xs.sum + l := by simp

private theorem weighted_ge (xs : List Nat) {l p : Nat} (hl : 1 ≤ l)
    (hp : 10 ≤ p + xs.sum) :
    10 * value (xs ++ [l]) ≤ weighted (xs ++ [l]) p := by
  induction xs generalizing p with
  | nil =>
    simp [weighted, value] at *
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left l hp
  | cons d xs ih =>
    have h := ih (p := p + d) (by simpa [Nat.add_assoc] using hp)
    have coeff : 10 * d ≤ d * (p + 10 * (xs ++ [l]).sum) := by
      rw [Nat.mul_comm 10]
      apply Nat.mul_le_mul_left d
      rw [sum_append_singleton]
      omega
    simp only [List.cons_append, weighted, value, Nat.mul_add 10]
    omega

private theorem sum_bound {d : Nat} {xs : List Nat} {l : Nat}
    (hd : 1 ≤ d) (hd' : d ≤ 9) (hl : 1 ≤ l)
    (fixed : deletionSum (d :: xs ++ [l]) = value (d :: xs ++ [l])) :
    d + xs.sum ≤ 9 := by
  by_cases ok : d + xs.sum ≤ 9
  · exact ok
  exfalso
  have compare := weighted_ge xs hl (p := d) (by omega)
  have coeff : 10 * d < d * (0 + 10 * (xs ++ [l]).sum) := by
    rw [Nat.mul_comm 10]
    apply Nat.mul_lt_mul_of_pos_left (by rw [sum_append_singleton]; omega) hd
  have equality : weighted (d :: xs ++ [l]) 0 = 10 * value (d :: xs ++ [l]) := by
    rw [weighted_eq, fixed, Nat.zero_mul, Nat.zero_add]
  change d * (0 + 10 * (xs ++ [l]).sum) + 10 * weighted (xs ++ [l]) (0 + d) =
    10 * (d + 10 * value (xs ++ [l])) at equality
  simp only [Nat.zero_add] at equality coeff
  omega

private def compatible (xs : List Nat) (p l carry : Nat) : Prop :=
  carry + weighted (xs ++ [l]) p = 10 * value (xs ++ [l])

private def coefficient (p r l d : Nat) : Nat := d * (p + 10 * (r - d + l) - 10)

private theorem compatible_nil {p l c : Nat} :
    compatible [] p l c ↔ c + l * p = 10 * l := by
  simp [compatible, weighted, value]

private theorem compatible_cons {d : Nat} {xs : List Nat} {p l c : Nat}
    (hl : 1 ≤ l) (h : compatible (d :: xs) p l c) :
    let u := c + coefficient p (d + xs.sum) l d
    u % 10 = 0 ∧ compatible xs (p + d) l (u / 10) := by
  simp only [compatible, List.cons_append, value, weighted, Nat.mul_add 10] at h ⊢
  have cn : d * (p + 10 * (xs ++ [l]).sum) =
      coefficient p (d + xs.sum) l d + 10 * d := by
    unfold coefficient
    rw [show d + xs.sum - d = xs.sum by omega, sum_append_singleton]
    have factor : p + 10 * (xs.sum + l) = p + 10 * (xs.sum + l) - 10 + 10 := by omega
    calc
      _ = d * (p + 10 * (xs.sum + l) - 10 + 10) := congrArg (d * ·) factor
      _ = _ := by rw [Nat.mul_add, Nat.mul_comm d 10]
  rw [cn] at h
  omega

private theorem zero_incompatible {xs : List Nat} {p l : Nat} (hl : 1 ≤ l)
    (hp : p ≤ 9) (empty : xs.sum = 0) : ¬ compatible xs p l 0 := by
  induction xs with
  | nil =>
    rw [compatible_nil, Nat.zero_add]
    have lt : l * p < l * 10 := Nat.mul_lt_mul_of_pos_left (by omega) hl
    rw [Nat.mul_comm l 10] at lt
    omega
  | cons d xs ih =>
    have hz : d = 0 := by simp at empty; omega
    subst d
    intro hc
    have next := (compatible_cons hl hc).2
    simp [coefficient] at next
    exact ih (by simpa using empty) next

private def carrySize (c : Nat) : Nat :=
  if c < 10 then 1 else if c < 100 then 2 else 3

private def rank (r c : Nat) : Nat := 4 * r + carrySize c

private theorem carry_progress {p r l d c : Nat}
    (hd : d ≤ 9) (hdr : d ≤ r) (tot : p + r + l ≤ 18)
    (cp : 0 < c) (cb : c ≤ 200) (modular : (c + coefficient p r l d) % 10 = 0) :
    let next := (c + coefficient p r l d) / 10
    0 < next ∧ next ≤ 200 ∧ rank (r - d) next < rank r c := by
  have factor : p + 10 * (r - d + l) - 10 ≤ 180 := by omega
  have coeff : coefficient p r l d ≤ 9 * 180 :=
    Nat.mul_le_mul hd factor
  have np : 0 < (c + coefficient p r l d) / 10 := by omega
  have nb : (c + coefficient p r l d) / 10 ≤ 200 := by omega
  refine ⟨np, nb, ?_⟩
  by_cases hz : d = 0
  · subst d
    simp [coefficient] at modular ⊢
    have c10 : ¬ c < 10 := by omega
    by_cases c100 : c < 100
    · simp [rank, carrySize, c10, c100, show c / 10 < 10 by omega]
    · simp [rank, carrySize, c10, c100, show ¬c / 10 < 10 by omega,
        show c / 10 < 100 by omega]
  · unfold rank
    have bounds (n : Nat) : 1 ≤ carrySize n ∧ carrySize n ≤ 3 := by
      unfold carrySize
      by_cases h₁ : n < 10 <;> by_cases h₂ : n < 100 <;> simp [h₁, h₂]
    have one := bounds c
    have two := bounds ((c + coefficient p r l d) / 10)
    omega

/-- Enumerate the remaining low digits. The leading digit is treated
    separately because its coefficient in the balance is negative. -/
private def search : Nat → Nat → Nat → Nat → Nat → List (List Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, p, r, l, c =>
    let finish := if r = 0 ∧ c + l * p = 10 * l then [[]] else []
    finish ++ (List.range (min 9 r + 1)).flatMap fun d =>
      let u := c + coefficient p r l d
      if 0 < u ∧ u % 10 = 0 then
        (search fuel (p + d) (r - d) l (u / 10)).map (d :: ·)
      else []

private theorem search_complete (fuel : Nat) (xs : List Nat) {p l c : Nat}
    (hl : 1 ≤ l) (small : ∀ d ∈ xs, d ≤ 9) (tot : p + xs.sum + l ≤ 18)
    (cp : 0 < c) (cb : c ≤ 200) (rk : rank xs.sum c < fuel)
    (h : compatible xs p l c) :
    xs ∈ search fuel p xs.sum l c := by
  induction fuel generalizing xs p c with
  | zero => omega
  | succ fuel ih =>
    cases xs with
    | nil =>
      apply List.mem_append_left
      have he := compatible_nil.mp h
      simp [he]
    | cons d xs =>
      have hd : d ≤ 9 := small d (by simp)
      have hd' : d ≤ (d :: xs).sum := by simp
      have next := compatible_cons hl h
      have progress := carry_progress hd hd' tot cp cb next.1
      have reduction : (d :: xs).sum - d = xs.sum := by simp
      unfold search
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
      have hu : 0 < c + coefficient p (d :: xs).sum l d := by omega
      rw [if_pos ⟨hu, next.1⟩, reduction]
      apply List.mem_map.mpr
      refine ⟨xs, ?_, rfl⟩
      apply ih xs (fun t ht => small t (by simp [ht]))
      · simp only [List.sum_cons] at tot
        omega
      · exact progress.1
      · exact progress.2.1
      · have decrease := progress.2.2
        rw [reduction] at decrease
        omega
      · exact next.2

private def candidates : List (List Nat) :=
  (List.range 9).flatMap fun r0 =>
    let r := r0 + 1
    (List.range 9).flatMap fun l0 =>
      let l := l0 + 1
      (List.range r).flatMap fun d0 =>
        let d := d0 + 1
        let c := d * (r - d + l - 1)
        if 0 < c then (search 40 d (r - d) l c).map (fun xs => d :: xs ++ [l]) else []

private theorem candidates_exact : candidates = [[6, 3], [4, 1, 3, 1]] := by
  decide


private theorem stripped_fixed {d l : Nat} {xs : List Nat}
    (hd : 1 ≤ d) (hl : 1 ≤ l)
    (small : ∀ t ∈ d :: xs ++ [l], t ≤ 9)
    (fixed : deletionSum (d :: xs ++ [l]) = value (d :: xs ++ [l])) :
    d :: xs ++ [l] = [6, 3] ∨ d :: xs ++ [l] = [4, 1, 3, 1] := by
  have hd9 := small d (by simp)
  have hl9 := small l (by simp)
  have hbound := sum_bound hd hd9 hl fixed
  have hsmall : ∀ t ∈ xs, t ≤ 9 := fun t ht => small t (by simp [ht])
  have h : compatible (d :: xs) 0 l 0 := by
    have eq : deletionSum (d :: (xs ++ [l])) = value (d :: (xs ++ [l])) := by
      simpa only [List.cons_append] using fixed
    simp [compatible, List.cons_append, weighted_eq, eq]
  let r := d + xs.sum
  let c := d * (r - d + l - 1)
  have shift : coefficient 0 r l d = 10 * c := by
    simp only [coefficient, Nat.zero_add, Nat.mul_sub, c]
    ac_rfl
  have next := (compatible_cons hl h).2
  change compatible xs (0 + d) l ((0 + coefficient 0 r l d) / 10) at next
  rw [Nat.zero_add, Nat.zero_add, shift, Nat.mul_div_cancel_left _ (by decide)] at next
  have cp : 0 < c := by
    by_cases zero : c = 0
    · have factor : r - d + l - 1 = 0 := by
        exact (Nat.mul_eq_zero.mp zero).resolve_left (by omega)
      have hs : xs.sum = 0 := by
        dsimp [r] at factor
        omega
      rw [zero] at next
      exact False.elim (zero_incompatible hl hd9 hs next)
    · omega
  have cb : c ≤ 200 := by
    have x : r - d + l - 1 ≤ 18 := by dsimp [r]; omega
    have le := Nat.mul_le_mul hd9 x
    omega
  have rk : rank xs.sum c < 40 := by
    unfold rank carrySize
    by_cases h₁ : c < 10 <;> by_cases h₂ : c < 100 <;> simp [h₁, h₂] <;> omega
  have search_has := search_complete 40 xs hl hsmall (by omega) cp cb rk next
  have listed : d :: xs ++ [l] ∈ candidates := by
    unfold candidates
    apply List.mem_flatMap.mpr
    refine ⟨r - 1, List.mem_range.mpr (by dsimp [r]; omega), ?_⟩
    rw [show r - 1 + 1 = r by dsimp [r]; omega]
    apply List.mem_flatMap.mpr
    refine ⟨l - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [show l - 1 + 1 = l by omega]
    apply List.mem_flatMap.mpr
    refine ⟨d - 1, List.mem_range.mpr (by dsimp [r]; omega), ?_⟩
    rw [show d - 1 + 1 = d by omega, if_pos cp]
    apply List.mem_map.mpr
    refine ⟨xs, ?_, rfl⟩
    simpa [r, c] using search_has
  simpa [candidates_exact] using listed

private theorem leading_fixed {l : Nat} (xs : List Nat)
    (hl : 1 ≤ l) (small : ∀ d ∈ xs ++ [l], d ≤ 9)
    (fixed : deletionSum (xs ++ [l]) = value (xs ++ [l])) :
    ∃ k, xs ++ [l] = List.replicate k 0 ++ [6, 3] ∨
         xs ++ [l] = List.replicate k 0 ++ [4, 1, 3, 1] := by
  induction xs with
  | nil =>
    simp [deletionSum, value] at fixed
    omega
  | cons d ds ih =>
    by_cases hz : d = 0
    · subst d
      have fixed' : deletionSum (ds ++ [l]) = value (ds ++ [l]) := by
        simp [deletionSum, value] at fixed
        omega
      obtain ⟨k, eq | eq⟩ := ih (fun d h => small d (by simp [h])) fixed'
      · exact ⟨k + 1, Or.inl (congrArg (0 :: ·) eq)⟩
      · exact ⟨k + 1, Or.inr (congrArg (0 :: ·) eq)⟩
    · exact ⟨0, stripped_fixed (by omega) hl small fixed⟩

private theorem pad_fixed (k : Nat) (ds : List Nat)
    (fixed : deletionSum ds = value ds) :
    deletionSum (List.replicate k 0 ++ ds) = value (List.replicate k 0 ++ ds) := by
  induction k with
  | zero => exact fixed
  | succ k ih => simp [List.replicate_succ, deletionSum, value, ih]

/-- A nonempty string of decimal digits with a nonzero leading digit is a
    fixed point exactly when it is 36 or 1314 followed by some zeros. -/
theorem fixed_digits (xs : List Nat) {l : Nat} (hl : 1 ≤ l)
    (small : ∀ d ∈ xs ++ [l], d ≤ 9) :
    deletionSum (xs ++ [l]) = value (xs ++ [l]) ↔
      ∃ k, xs ++ [l] = List.replicate k 0 ++ [6, 3] ∨
           xs ++ [l] = List.replicate k 0 ++ [4, 1, 3, 1] := by
  constructor
  · exact leading_fixed xs hl small
  · rintro ⟨k, eq | eq⟩ <;> rw [eq]
    · exact pad_fixed k [6, 3] (by decide)
    · exact pad_fixed k [4, 1, 3, 1] (by decide)


private theorem value_pad (k : Nat) (ds : List Nat) :
    value (List.replicate k 0 ++ ds) = value ds * 10^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, value, ih, Nat.pow_succ]
    ac_rfl

/-- A decimal expansion is empty for zero or ends with a nonzero leading
    digit. Its digits are in units-first order. -/
def DecimalExpansion (n : Nat) (ds : List Nat) : Prop :=
  value ds = n ∧ (∀ d ∈ ds, d ≤ 9) ∧
    (ds = [] ∨ ∃ xs l, ds = xs ++ [l] ∧ 1 ≤ l)

/-- The exact fixed points of the digit deletion-product map. -/
theorem fixed_points (n : Nat) :
    (∃ ds, DecimalExpansion n ds ∧ deletionSum ds = n) ↔
      n = 0 ∨ ∃ k : Nat, n = 36 * 10^k ∨ n = 1314 * 10^k := by
  constructor
  · rintro ⟨ds, ⟨number, small, empty | leading⟩, fixed⟩
    · subst ds
      exact Or.inl number.symm
    · obtain ⟨xs, l, rfl, hl⟩ := leading
      obtain ⟨k, form | form⟩ := (fixed_digits xs hl small).mp (fixed.trans number.symm)
      · exact Or.inr ⟨k, Or.inl (by rw [← number, form, value_pad]; rfl)⟩
      · exact Or.inr ⟨k, Or.inr (by rw [← number, form, value_pad]; rfl)⟩
  · rintro (rfl | ⟨k, rfl | rfl⟩)
    · exact ⟨[], ⟨rfl, by simp, Or.inl rfl⟩, rfl⟩
    · let ds := List.replicate k 0 ++ [6, 3]
      have number : value ds = 36 * 10^k := by rw [value_pad]; rfl
      refine ⟨ds, ⟨number, ?_, Or.inr ⟨List.replicate k 0 ++ [6], 3, by simp [ds, List.append_assoc], by decide⟩⟩,
        (pad_fixed k [6, 3] (by decide)).trans number⟩
      intro d hd
      simp only [ds, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      omega
    · let ds := List.replicate k 0 ++ [4, 1, 3, 1]
      have number : value ds = 1314 * 10^k := by rw [value_pad]; rfl
      refine ⟨ds, ⟨number, ?_, Or.inr ⟨List.replicate k 0 ++ [4, 1, 3], 1, by simp [ds, List.append_assoc],
        by decide⟩⟩, (pad_fixed k [4, 1, 3, 1] (by decide)).trans number⟩
      intro d hd
      simp only [ds, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      omega

end FrontierMath.OeisA391636
