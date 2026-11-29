import FrontierMath.OeisA399306Lucas

namespace FrontierMath.OeisA094350

open FrontierMath.OeisA399306

/-- No adjacent units in the units-first bit string. -/
def NoAdjacent (ds : List Bool) : Prop :=
  ∀ u v : List Bool, ds ≠ u ++ true :: true :: v

private theorem NoAdjacent.dropPrefix {u ds : List Bool} (h : NoAdjacent (u ++ ds)) :
    NoAdjacent ds := by
  rintro a b rfl
  exact h (u ++ a) b (by simp)

/-- Read from the units end: zero or more copies of 0100, followed by 0101. -/
def blockSuffix : List Bool → Bool
  | false :: true :: false :: true :: _ => true
  | false :: true :: false :: false :: ds => blockSuffix ds
  | _ => false

private def repeats (k : ℕ) : List Bool :=
  (List.replicate k [false,true,false,false]).flatten

private theorem decode_suffix : ∀ ds : List Bool, blockSuffix ds = true →
    ∃ k tail, ds = repeats k ++ [false,true,false,true] ++ tail
  | false::true::false::true::tail, _ => ⟨0,tail,rfl⟩
  | false::true::false::false::ds, h => by
      obtain ⟨k,tail,he⟩ := decode_suffix ds h
      exact ⟨k+1,tail, by simp [repeats,List.replicate_succ] at he ⊢; exact he⟩
  | [], h | true::_, h | [false], h | false::false::_, h | [false,true], h
  | false::true::true::_, h | [false,true,false], h => by simp [blockSuffix] at h

private theorem encode_suffix (k : ℕ) (tail : List Bool) :
    blockSuffix (repeats k ++ [false,true,false,true] ++ tail) = true := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- The accepted suffix in the conventional most-significant-first spelling is
1010 followed by k copies of 0010. -/
theorem blockSuffix_iff_written (ds : List Bool) : blockSuffix ds = true ↔
    ∃ k pre, ds.reverse = pre ++ [true,false,true,false] ++
      (List.replicate k [false,false,true,false]).flatten := by
  constructor
  · intro h
    obtain ⟨k,tail,rfl⟩ := decode_suffix ds h
    refine ⟨k,tail.reverse, ?_⟩
    simp [repeats,List.reverse_append,List.reverse_flatten,List.map_replicate,List.append_assoc]
  · rintro ⟨k,pre,h⟩
    have he := congrArg List.reverse h
    simp [List.reverse_append,List.reverse_flatten,List.map_replicate,List.append_assoc] at he
    rw [he]
    simpa [repeats,List.append_assoc] using encode_suffix k pre.reverse

/-- In conventional digit order the word ends in 1 or in 1010(0010)^k. -/
def WrittenSuffix (word : List Bool) : Prop :=
  (∃ pre, word = pre ++ [true]) ∨
  ∃ k pre, word = pre ++ [true,false,true,false] ++ (List.replicate k [false,false,true,false]).flatten

private theorem last_one_iff (ds : List Bool) : ds[0]?.getD false = true ↔
    ∃ pre, ds.reverse = pre ++ [true] := by
  constructor
  · cases ds with
    | nil => simp
    | cons d tail =>
      cases d
      · simp
      · exact fun _ => ⟨tail.reverse, List.reverse_cons⟩
  · rintro ⟨pre,he⟩
    have h := congrArg List.reverse he
    simp [List.reverse_append] at h
    rw [h]
    rfl

section ordered
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

private def signValue (t : K) (ds : List Bool) : K := 5 * errorEval t ds + 3 + t

private theorem sign_step {t : K} (hq : t^2+t=1) (ds : List Bool) :
    signValue t (false::true::false::false::ds) = t^4 * signValue t ds := by
  have h4 : t^4=2-3*t := by
    calc
      _ = t * t^3 := by ring
      _ = t*(2*t-1) := by rw [tCube hq]
      _ = 2-3*t := by nlinarith only [hq]
  have he : 3 - 4*t = t^4 * (3+t) := by
    rw [h4]
    nlinarith only [hq]
  simp only [signValue,errorEval,bit,Bool.false_eq_true, ↓reduceIte]
  nlinarith only [he]

private theorem positive_first {t : K} (ht : 0<t) (ht1 : t<1)
    (hq : t^2+t=1) (ds : List Bool) : 0 < signValue t (true::ds) := by
  have hh := mul_lt_mul_of_pos_left (eval_bounds ht ht1 hq ds).2 ht
  simp only [signValue,errorEval,bit,↓reduceIte]
  nlinarith only [hh,hq,ht]

private theorem positive_zeros {t : K} (ht : 0<t) (ht1 : t<1)
    (hq : t^2+t=1) (ds : List Bool) : 0 < signValue t (false::false::ds) := by
  have h := mul_lt_mul_of_pos_left (eval_bounds ht ht1 hq ds).1 (pow_pos ht 2)
  have ha : 1 < 3*t := by
    have htSq := mul_lt_mul_of_pos_right ht1 ht
    nlinarith only [htSq,hq]
  simp only [signValue,errorEval,bit,Bool.false_eq_true,↓reduceIte]
  nlinarith only [h,hq,ha]

private theorem negative_stop {t : K} (ht : 0<t) (ht1 : t<1)
    (hq : t^2+t=1) (hs : 8*t<5) (ds : List Bool) :
    signValue t (false::true::false::true::false::ds) < 0 := by
  have hh := (second_error ht ht1 hq ds).2
  rw [tCube hq,tFifth hq] at hh
  unfold signValue
  linarith

/-- The sign comparison is strict in both directions, including on short words. -/
private theorem sign_classify {t : K} (ht : 0<t) (ht1 : t<1) (hq : t^2+t=1) (hs : 8*t<5) :
    ∀ ds : List Bool, NoAdjacent ds →
      if blockSuffix ds then signValue t ds < 0 else 0 < signValue t ds
  | [], _ => by simp [blockSuffix,signValue,errorEval]; linarith
  | true::ds, _ => by simpa [blockSuffix] using positive_first ht ht1 hq ds
  | [false], _ => by simp [blockSuffix,signValue,errorEval,bit]; linarith
  | false::false::ds, _ => by simpa [blockSuffix] using positive_zeros ht ht1 hq ds
  | [false,true], _ => by simp [blockSuffix,signValue,errorEval,bit]; linarith
  | false::true::true::ds, h => False.elim (h [false] ds rfl)
  | [false,true,false], _ => by simp [blockSuffix,signValue,errorEval,bit]; linarith
  | [false,true,false,true], _ => by
      have hp := negative_stop ht ht1 hq hs []
      simpa [blockSuffix,signValue,errorEval,bit] using hp
  | false::true::false::true::true::ds, h => False.elim (h [false,true,false] ds rfl)
  | false::true::false::true::false::ds, _ => by
      simpa [blockSuffix] using negative_stop ht ht1 hq hs ds
  | false::true::false::false::ds, h => by
      have hd := NoAdjacent.dropPrefix (u := [false,true,false,false]) h
      have ih := sign_classify ht ht1 hq hs ds hd
      rw [blockSuffix,sign_step hq]
      by_cases htest : blockSuffix ds = true
      · simp only [htest,if_true] at ih ⊢
        exact mul_neg_of_pos_of_neg (pow_pos ht _) ih
      · simp only [htest] at ih ⊢
        exact mul_pos (pow_pos ht _) ih

theorem error_negative_iff {t : K} (ht : 0<t) (ht1 : t<1)
    (hq : t^2+t=1) (hs : 8*t<5) {ds : List Bool} (ha : NoAdjacent ds) :
    5*errorEval t ds + 3 + t ≤ 0 ↔ blockSuffix ds = true := by
  have h := sign_classify ht ht1 hq hs ds ha
  by_cases he : blockSuffix ds = true
  · simpa only [he,if_true,signValue,iff_true] using
      (show signValue t ds ≤ 0 from le_of_lt (by simpa [he] using h))
  · simp only [he,signValue] at h
    simp [he,not_le.mpr h]

/-- An integer lies in the short interval just above the boundary. -/
def HasGap (t α : K) (ds : List Bool) : Prop := ∃ y : ℕ,
  0 < (y : K) - (t*α)*((lucasValue ds : K)+1) ∧
  5*((y : K) - (t*α)*((lucasValue ds : K)+1)) ≤ 2

theorem low_zero_gap_iff {t α : K} (ht : 0<t) (hα : 0<α) (ht1 : t<1)
    (hq : t^2+t=1) (hinv : (1+2*t)*α=1) (hs : 8*t<5)
    {ds : List Bool} (ha : NoAdjacent ds) (hzero : ds[0]?.getD false = false) :
    HasGap t α ds ↔ blockSuffix ds = true := by
  let f := fibonacciValue ds
  let E := errorEval t ds
  let bound := (t*α)*((lucasValue ds : K)+1)
  have iden : (f : K)-bound = α*(E-t) := by
    dsimp [f,bound,E]
    rw [lucas_error_identity hq hinv]
    ring
  have hlow : -1 < E := (eval_bounds ht ht1 hq ds).1
  have hhigh : E < t := by
    cases ds with
    | nil => simpa [E,errorEval] using ht
    | cons d ds =>
      cases d
      · have hh := mul_lt_mul_of_pos_left (eval_bounds ht ht1 hq ds).1 ht
        simp [E,errorEval,bit]
        linarith
      · simp at hzero
  have hneg : (f : K) - bound < 0 := by rw [iden]; exact mul_neg_of_pos_of_neg hα (by linarith)
  have hpos : -1 < (f : K)-bound := by
    rw [iden]
    have hh := mul_lt_mul_of_pos_left hlow hα
    have hprod := mul_pos ht hα
    nlinarith only [hh,hprod,hinv]
  have threshold : 5*((f : K)+1-bound)-2 = α*(5*E+3+t) := by
    nlinarith only [iden,hinv]
  have criterion := error_negative_iff ht ht1 hq hs ha
  change 5*E+3+t ≤ 0 ↔ blockSuffix ds = true at criterion
  change (∃ y : ℕ, 0 < (y : K) - bound ∧ 5*((y : K) - bound) ≤ 2) ↔ _
  constructor
  · rintro ⟨y,hy,hy'⟩
    have hfy : (f : K) < (y : K) := by linarith
    have hyt : (y : K) < (f : K)+2 := by linarith
    have fn : f < y := by exact_mod_cast hfy
    have yn : y < f+2 := by exact_mod_cast hyt
    have eq : y=f+1 := by omega
    rw [eq,Nat.cast_add,Nat.cast_one] at hy'
    apply criterion.mp
    by_contra! h
    have := mul_pos hα h
    linarith
  · intro h
    have hh := mul_nonpos_of_nonneg_of_nonpos hα.le (criterion.mpr h)
    refine ⟨f+1,?_,?_⟩ <;> rw [Nat.cast_add,Nat.cast_one] <;> linarith

/-- On canonical Lucas words, the first digit being 1 rules out digits 1 and 2.
The other case is precisely the repeating-block suffix. -/
theorem gap_iff_suffix {t α : K} (ht : 0<t) (hα : 0<α) (ht1 : t<1)
    (hq : t^2+t=1) (hinv : (1+2*t)*α=1) (hs : 8*t<5)
    {ds : List Bool} (ha : NoAdjacent ds)
    (low : ds[0]?.getD false = true → ds[1]?.getD false = false ∧ ds[2]?.getD false = false) :
    HasGap t α ds ↔ ds[0]?.getD false = true ∨ blockSuffix ds = true := by
  by_cases first : ds[0]?.getD false = true
  · simp only [first,true_or,iff_true]
    obtain ⟨tail,hh⟩ := first_padded_shape ds first (low first).1 (low first).2
    apply lucas_padded_suffix_gap ht hα hq hinv hs
    exact ⟨tail,Or.inl hh⟩
  · have hzero : ds[0]?.getD false = false := Bool.eq_false_iff.mpr first
    simpa [first] using low_zero_gap_iff ht hα ht1 hq hinv hs ha hzero

/-- The numerical interval criterion is exactly the conjectured suffix language. -/
theorem gap_iff_written {t α : K} (ht : 0<t) (hα : 0<α) (ht1 : t<1)
    (hq : t^2+t=1) (hinv : (1+2*t)*α=1) (hs : 8*t<5)
    {ds : List Bool} (ha : NoAdjacent ds)
    (low : ds[0]?.getD false = true → ds[1]?.getD false = false ∧ ds[2]?.getD false = false) :
    HasGap t α ds ↔ WrittenSuffix ds.reverse :=
  (gap_iff_suffix ht hα ht1 hq hinv hs ha low).trans
    (or_congr (last_one_iff ds) (blockSuffix_iff_written ds))

end ordered
end FrontierMath.OeisA094350
